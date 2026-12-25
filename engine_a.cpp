#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <string>
#include <sys/wait.h>
#include <vector>
using namespace std;
using u32 = uint32_t;
using u64 = uint64_t;
using i64 = long long;

// Engine A for Erdos #432:
// Exact Prime-Pair Decomposition + Full Exact Kernelization (simplicial folding + general subset dominance)
// + Connected Component Decomposition + Pure C++ Prime-Clique Slack-Branching MIS
// (with exact CaDiCaL fallback only on rare kernel components exceeding 50,000 B&B nodes).

static string CADICAL_BIN = "cadical";
static string TMP_PREF = "/tmp/e432_a_fb";
int max_kernel_seen = 0;
long long bb_solved = 0, fb_solved = 0;

struct CliqueSlackMIS {
    int n, W;
    vector<vector<u64>> adj;
    vector<vector<u64>> cliques;
    vector<int> best_set, cur_set;
    bool found;
    bool aborted;
    int nodes;
    static constexpr int NODE_LIMIT = 5000;
    vector<vector<int>> raw_pclqs; // prime cliques (for O(K) Sinz AtMostOne in fallback_sat)

    CliqueSlackMIS(int n_) : n(n_), W((n_ + 63) / 64), adj(n_, vector<u64>(W, 0)), found(false), aborted(false), nodes(0) {}

    void add_edge(int u, int v) {
        adj[u][v >> 6] |= (1ULL << (v & 63));
        adj[v][u >> 6] |= (1ULL << (u & 63));
    }

    int popcount_vec(const vector<u64>& bs) const {
        int s = 0;
        for (u64 x : bs) s += __builtin_popcountll(x);
        return s;
    }

    void build_cliques(const vector<vector<u64>>& prime_cliques) {
        cliques.clear();
        vector<u64> uncov(W, 0);
        for (int i = 0; i < n; ++i) uncov[i >> 6] |= (1ULL << (i & 63));
        int rem_cnt = n;
        for (const auto& pc : prime_cliques) {
            int hit = 0;
            for (int w = 0; w < W; ++w) hit += __builtin_popcountll(uncov[w] & pc[w]);
            if (hit >= 2) {
                vector<u64> c(W, 0);
                for (int w = 0; w < W; ++w) {
                    u64 m = uncov[w] & pc[w];
                    c[w] = m;
                    uncov[w] &= ~m;
                }
                cliques.push_back(std::move(c));
                rem_cnt -= hit;
                if (rem_cnt == 0) break;
            }
        }
        if (rem_cnt > 0) {
            for (int w = 0; w < W; ++w) {
                u64 m = uncov[w];
                while (m) {
                    int b = __builtin_ctzll(m);
                    m &= m - 1;
                    vector<u64> c(W, 0);
                    c[w] = (1ULL << b);
                    cliques.push_back(std::move(c));
                }
            }
        }
    }

    void dfs(const vector<u64>& rem, const vector<int>& c_ids, int need) {
        if (found || aborted) return;
        if (++nodes > NODE_LIMIT) { aborted = true; return; }
        if (need <= 0) {
            found = true;
            best_set = cur_set;
            return;
        }
        int slack = (int)c_ids.size() - need;
        if (slack < 0) return;

        vector<int> live_c;
        live_c.reserve(c_ids.size());
        int best_ci = -1, best_sz = 1e9;
        for (int ci : c_ids) {
            int sz = 0;
            for (int w = 0; w < W; ++w) sz += __builtin_popcountll(rem[w] & cliques[ci][w]);
            if (sz == 0) {
                if (--slack < 0) return;
                continue;
            }
            live_c.push_back(ci);
            if (sz < best_sz) { best_sz = sz; best_ci = ci; }
        }
        if ((int)live_c.size() < need) return;
        slack = (int)live_c.size() - need;

        vector<int> vs;
        vs.reserve(best_sz);
        for (int w = 0; w < W; ++w) {
            u64 m = rem[w] & cliques[best_ci][w];
            while (m) {
                int b = __builtin_ctzll(m);
                vs.push_back((w << 6) | b);
                m &= m - 1;
            }
        }
        vector<int> next_c;
        next_c.reserve(live_c.size() - 1);
        for (int ci : live_c) if (ci != best_ci) next_c.push_back(ci);

        for (int v : vs) {
            vector<u64> next_rem(W, 0);
            for (int w = 0; w < W; ++w) next_rem[w] = rem[w] & ~adj[v][w];
            next_rem[v >> 6] &= ~(1ULL << (v & 63));
            cur_set.push_back(v);
            dfs(next_rem, next_c, need - 1);
            cur_set.pop_back();
            if (found || aborted) return;
        }
        if (slack > 0) {
            vector<u64> next_rem = rem;
            for (int w = 0; w < W; ++w) next_rem[w] &= ~cliques[best_ci][w];
            dfs(next_rem, next_c, need);
        }
    }

    // Exact SAT fallback on the kernelized component (O(K) Sinz prime-clique AtMostOne + clique slack)
    pair<bool, vector<int>> fallback_sat(int target) const {
        int U = (int)cliques.size();
        int slack = U - target;
        int nvars = n;
        vector<vector<int>> cls;
        auto add_amo = [&](const vector<int>& xs) {
            int m = (int)xs.size();
            if (m <= 1) return;
            if (m <= 4) {
                for (int i = 0; i < m; ++i)
                    for (int j = i + 1; j < m; ++j)
                        cls.push_back({-xs[i], -xs[j]});
                return;
            }
            vector<int> s(m - 1);
            for (int i = 0; i < m - 1; ++i) s[i] = ++nvars;
            cls.push_back({-xs[0], s[0]});
            for (int i = 1; i < m - 1; ++i) {
                cls.push_back({-xs[i], s[i]});
                cls.push_back({-s[i - 1], s[i]});
                cls.push_back({-xs[i], -s[i - 1]});
            }
            cls.push_back({-xs[m - 1], -s[m - 2]});
        };
        for (const auto& clq : raw_pclqs) {
            vector<int> lits;
            lits.reserve(clq.size());
            for (int u : clq) lits.push_back(u + 1);
            add_amo(lits);
        }
        vector<int> svs;
        for (const auto& c : cliques) {
            int sv = ++nvars;
            svs.push_back(sv);
            vector<int> cl = {sv};
            for (int w = 0; w < W; ++w) {
                u64 m = c[w];
                while (m) {
                    int b = __builtin_ctzll(m);
                    m &= m - 1;
                    cl.push_back(((w << 6) | b) + 1);
                }
            }
            cls.push_back(std::move(cl));
        }
        // AtMostK(svs, slack)
        if (slack == 0) {
            for (int x : svs) cls.push_back({-x});
        } else if (slack < U) {
            int m = U;
            vector<vector<int>> s(m - 1, vector<int>(slack));
            for (int i = 0; i < m - 1; ++i)
                for (int j = 0; j < slack; ++j) s[i][j] = ++nvars;
            cls.push_back({-svs[0], s[0][0]});
            for (int j = 1; j < slack; ++j) cls.push_back({-s[0][j]});
            for (int i = 1; i < m - 1; ++i) {
                cls.push_back({-svs[i], s[i][0]});
                cls.push_back({-s[i - 1][0], s[i][0]});
                for (int j = 1; j < slack; ++j) {
                    cls.push_back({-svs[i], -s[i - 1][j - 1], s[i][j]});
                    cls.push_back({-s[i - 1][j], s[i][j]});
                }
                cls.push_back({-svs[i], -s[i - 1][slack - 1]});
            }
            cls.push_back({-svs[m - 1], -s[m - 2][slack - 1]});
        }
        string cnf_p = TMP_PREF + ".cnf", out_p = TMP_PREF + ".out";
        FILE* f = fopen(cnf_p.c_str(), "w");
        fprintf(f, "p cnf %d %zu\n", nvars, cls.size());
        for (const auto& cl : cls) {
            for (int lit : cl) fprintf(f, "%d ", lit);
            fputs("0\n", f);
        }
        fclose(f);
        string cmd = CADICAL_BIN + " -q " + cnf_p + " > " + out_p;
        int rc = system(cmd.c_str());
        int code = WIFEXITED(rc) ? WEXITSTATUS(rc) : -1;
        if (code == 20) return {false, {}};
        if (code != 10) { cerr << "FATAL: fallback cadical code=" << code << "\n"; exit(3); }
        vector<int> chosen;
        ifstream fin(out_p);
        string tok;
        while (fin >> tok) {
            if (tok == "v") continue;
            if (tok == "s" || tok == "c") { string line; getline(fin, line); continue; }
            int lit = atoi(tok.c_str());
            if (lit > 0 && lit <= n) chosen.push_back(lit - 1);
        }
        return {true, chosen};
    }

    pair<bool, vector<int>> decide_ge(int target) {
        if (target <= 0) return {true, {}};
        if ((int)cliques.size() < target) return {false, {}};
        vector<u64> rem(W, 0);
        for (int i = 0; i < n; ++i) rem[i >> 6] |= (1ULL << (i & 63));
        vector<int> all_c(cliques.size());
        iota(all_c.begin(), all_c.end(), 0);
        found = false;
        aborted = false;
        nodes = 0;
        best_set.clear();
        cur_set.clear();
        dfs(rem, all_c, target);
        if (aborted) {
            ++fb_solved;
            return fallback_sat(target);
        }
        ++bb_solved;
        return {found, best_set};
    }
};

struct Solver432 {
    int XMAX;
    vector<int> spf;
    vector<uint8_t> is_prime;
    vector<int> primes;
    vector<vector<int>> pfac_single;

    Solver432(int xmax) : XMAX(xmax), spf(xmax + 1, 0), is_prime(xmax + 1, 0), pfac_single(xmax + 1) {
        for (int i = 2; i <= xmax; ++i) {
            if (spf[i] == 0) { spf[i] = i; is_prime[i] = 1; primes.push_back(i); }
            for (int p : primes) {
                if (p > spf[i] || (i64)i * p > xmax) break;
                spf[i * p] = p;
            }
        }
        for (int i = 3; i <= xmax; i += 2) {
            int t = i;
            auto& pf = pfac_single[i];
            while (t > 1) { int p = spf[t]; pf.push_back(p); while (t % p == 0) t /= p; }
        }
    }

    int upper_bound_d(int d, int x) const {
        int sq = 1;
        while ((sq + 1) * (sq + 1) <= x) ++sq;
        int sd = 0;
        for (int p : primes) { if (p > sq) break; if (d % p != 0) ++sd; }
        int mstar = 0;
        for (int p : primes) {
            if (p <= sq) continue;
            if (p + d > x) break;
            if (!is_prime[p + d]) continue;
            if (p - d > sq && is_prime[p - d]) continue;
            int len = 1, cur = p;
            while (cur + d <= x && is_prime[cur + d]) { cur += d; ++len; }
            mstar += (len / 2);
        }
        return mstar + sd;
    }

    pair<bool, vector<int>> decide_d_ge(int d, int x, int target) const {
        if (upper_bound_d(d, x) < target) return {false, {}};
        vector<int> vs;
        vs.reserve(x / 3);
        for (int v = 3; v + d <= x; v += 2) if (std::gcd(v, d) == 1) vs.push_back(v);
        int M = (int)vs.size();
        if (M < target) return {false, {}};

        vector<int> pcount(x + 1, 0);
        for (int i = 0; i < M; ++i) {
            for (int p : pfac_single[vs[i]]) pcount[p]++;
            for (int p : pfac_single[vs[i] + d]) pcount[p]++;
        }

        vector<uint8_t> alive(M, 1);
        vector<int> p_id(x + 1, -1);
        int num_sp = 0;
        for (int p : primes) { if (p > x) break; if (pcount[p] >= 2) p_id[p] = num_sp++; }
        vector<vector<int>> sh_primes(M);
        vector<vector<int>> prime_cands(num_sp);
        vector<int> alive_pcount(num_sp, 0);
        for (int i = 0; i < M; ++i) {
            for (int p : pfac_single[vs[i]]) {
                int id = p_id[p];
                if (id >= 0) { sh_primes[i].push_back(id); prime_cands[id].push_back(i); alive_pcount[id]++; }
            }
            for (int p : pfac_single[vs[i] + d]) {
                int id = p_id[p];
                if (id >= 0) { sh_primes[i].push_back(id); prime_cands[id].push_back(i); alive_pcount[id]++; }
            }
            sort(sh_primes[i].begin(), sh_primes[i].end());
        }

        vector<int> chosen;
        auto remove_cand = [&](int i) {
            if (!alive[i]) return;
            alive[i] = 0;
            for (int pid : sh_primes[i]) alive_pcount[pid]--;
        };
        auto pick_cand = [&](int i) {
            chosen.push_back(vs[i]);
            vector<int> pids = sh_primes[i];
            remove_cand(i);
            for (int pid : pids) {
                for (int j : prime_cands[pid]) if (alive[j]) remove_cand(j);
            }
        };

        bool changed = true;
        while (changed) {
            changed = false;
            for (int i = 0; i < M; ++i) {
                if (!alive[i]) continue;
                int eff_cnt = 0;
                for (int pid : sh_primes[i]) {
                    if (alive_pcount[pid] >= 2) { if (++eff_cnt >= 2) break; }
                }
                if (eff_cnt <= 1) { pick_cand(i); changed = true; }
            }
            if (changed) continue;
            for (int i = 0; i < M; ++i) {
                if (!alive[i]) continue;
                int ei[16], ec = 0, best_p = -1, best_cnt = 1e9;
                for (int pid : sh_primes[i]) {
                    if (alive_pcount[pid] >= 2) {
                        ei[ec++] = pid;
                        if (alive_pcount[pid] < best_cnt) { best_cnt = alive_pcount[pid]; best_p = pid; }
                    }
                }
                if (ec == 0) { pick_cand(i); changed = true; continue; }
                for (int j : prime_cands[best_p]) {
                    if (!alive[j] || j == i || (int)sh_primes[j].size() < ec) continue;
                    bool sub = true;
                    for (int k = 0; k < ec; ++k) {
                        if (!binary_search(sh_primes[j].begin(), sh_primes[j].end(), ei[k])) { sub = false; break; }
                    }
                    if (sub) { remove_cand(j); changed = true; }
                }
            }
        }

        int need = target - (int)chosen.size();
        if (need <= 0) return {true, chosen};

        vector<int> rem_ids;
        for (int i = 0; i < M; ++i) if (alive[i]) rem_ids.push_back(i);
        int K = (int)rem_ids.size();
        if (K > max_kernel_seen) max_kernel_seen = K;
        if (K < need) return {false, {}};

        int active_p = 0;
        for (int pid = 0; pid < num_sp; ++pid) if (alive_pcount[pid] >= 2) ++active_p;
        if (min(K, active_p) < need) return {false, {}};

        vector<int> loc_id(M, -1);
        for (int idx = 0; idx < K; ++idx) loc_id[rem_ids[idx]] = idx;
        vector<vector<int>> adj(K);
        vector<vector<int>> p_clqs;
        for (int pid = 0; pid < num_sp; ++pid) {
            if (alive_pcount[pid] < 2) continue;
            vector<int> clq;
            for (int j : prime_cands[pid]) if (alive[j]) clq.push_back(loc_id[j]);
            if (clq.size() >= 2) {
                p_clqs.push_back(clq);
                for (size_t a = 0; a < clq.size(); ++a)
                    for (size_t b = a + 1; b < clq.size(); ++b) {
                        adj[clq[a]].push_back(clq[b]);
                        adj[clq[b]].push_back(clq[a]);
                    }
            }
        }
        for (int i = 0; i < K; ++i) {
            sort(adj[i].begin(), adj[i].end());
            adj[i].erase(unique(adj[i].begin(), adj[i].end()), adj[i].end());
        }

        vector<uint8_t> vis(K, 0);
        vector<vector<int>> comps;
        for (int i = 0; i < K; ++i) {
            if (vis[i]) continue;
            vector<int> comp, st = {i};
            vis[i] = 1;
            while (!st.empty()) {
                int u = st.back(); st.pop_back();
                comp.push_back(u);
                for (int w : adj[u]) if (!vis[w]) { vis[w] = 1; st.push_back(w); }
            }
            comps.push_back(std::move(comp));
        }
        sort(comps.begin(), comps.end(), [](const auto& a, const auto& b) { return a.size() < b.size(); });

        int n_comps = (int)comps.size();
        vector<CliqueSlackMIS> mis_objs;
        mis_objs.reserve(n_comps);
        vector<int> comp_of(K, -1), loc_in_comp(K, -1);
        vector<vector<vector<u64>>> comp_pclqs(n_comps);
        for (int ci = 0; ci < n_comps; ++ci) {
            int C = (int)comps[ci].size();
            for (int a = 0; a < C; ++a) { comp_of[comps[ci][a]] = ci; loc_in_comp[comps[ci][a]] = a; }
            mis_objs.emplace_back(C);
            for (int a = 0; a < C; ++a)
                for (int w : adj[comps[ci][a]])
                    if (loc_in_comp[w] > a) mis_objs.back().add_edge(a, loc_in_comp[w]);
        }
        for (const auto& clq : p_clqs) {
            int ci = comp_of[clq[0]];
            auto& Mobj = mis_objs[ci];
            vector<u64> mask(Mobj.W, 0);
            vector<int> loc_clq;
            loc_clq.reserve(clq.size());
            for (int u : clq) { int a = loc_in_comp[u]; mask[a >> 6] |= (1ULL << (a & 63)); loc_clq.push_back(a); }
            comp_pclqs[ci].push_back(std::move(mask));
            Mobj.raw_pclqs.push_back(std::move(loc_clq));
        }

        int total_ub = 0;
        vector<int> comp_ub(n_comps, 0);
        for (int ci = 0; ci < n_comps; ++ci) {
            auto& Mobj = mis_objs[ci];
            sort(comp_pclqs[ci].begin(), comp_pclqs[ci].end(), [&](const auto& a, const auto& b) {
                return Mobj.popcount_vec(a) > Mobj.popcount_vec(b);
            });
            Mobj.build_cliques(comp_pclqs[ci]);
            comp_ub[ci] = (int)Mobj.cliques.size();
            total_ub += comp_ub[ci];
        }
        if (total_ub < need) return {false, {}};

        int rem_ub = total_ub;
        for (int ci = 0; ci < n_comps; ++ci) {
            rem_ub -= comp_ub[ci];
            int min_req = max(0, need - rem_ub);
            if (ci == n_comps - 1) {
                auto [ok, sol] = mis_objs[ci].decide_ge(min_req);
                if (!ok) return {false, {}};
                for (int a : sol) chosen.push_back(vs[rem_ids[comps[ci][a]]]);
                return {true, chosen};
            } else {
                bool got = false;
                for (int t = comp_ub[ci]; t >= min_req; --t) {
                    auto [ok, sol] = mis_objs[ci].decide_ge(t);
                    if (ok) {
                        for (int a : sol) chosen.push_back(vs[rem_ids[comps[ci][a]]]);
                        need -= (int)sol.size();
                        got = true;
                        break;
                    }
                }
                if (!got) return {false, {}};
                if (need <= 0) return {true, chosen};
            }
        }
        return {need <= 0, chosen};
    }
};

int main(int argc, char** argv) {
    int XMAX = (argc > 1) ? atoi(argv[1]) : 10247;
    int N_STOP = (argc > 2) ? atoi(argv[2]) : 1000;
    if (argc > 3) TMP_PREF = argv[3];
    if (argc > 4) CADICAL_BIN = argv[4];
    auto t0 = chrono::steady_clock::now();
    Solver432 S(XMAX);

    vector<vector<int>> pp_hi(XMAX + 1);
    vector<int> odd_primes;
    for (int p : S.primes) if (p >= 3) odd_primes.push_back(p);
    for (size_t i = 0; i < odd_primes.size(); ++i) {
        int q = odd_primes[i];
        for (size_t j = 0; j < i; ++j) pp_hi[q - odd_primes[j]].push_back(q);
    }
    auto get_P2 = [&](int d, int x) -> int {
        const auto& v = pp_hi[d];
        return (int)(upper_bound(v.begin(), v.end(), x) - v.begin());
    };
    auto get_pi_sq = [&](int x) -> int {
        int sq = 1;
        while ((sq + 1) * (sq + 1) <= x) ++sq;
        return (int)(upper_bound(S.primes.begin(), S.primes.end(), sq) - S.primes.begin());
    };

    vector<int> L_val(N_STOP + 5, 0), L_d(N_STOP + 5, 0);
    vector<vector<int>> L_wit(N_STOP + 5);
    long long exact_calls = 0;
    int x_prev = 9, last_win_d = 2, n_max = 1;

    for (int n = 2; n <= N_STOP; ++n) {
        int x_lo = x_prev + 2;
        if (x_lo > XMAX) break;
        int U = XMAX + 2, best_d = -1;
        vector<int> best_wit;

        auto find_min_x_for_d = [&](int d, int lo, int hi_cap) -> pair<int, vector<int>> {
            if (hi_cap < lo) return {hi_cap + 2, {}};
            if (get_P2(d, hi_cap) + get_pi_sq(hi_cap) < n) return {hi_cap + 2, {}};
            if (S.upper_bound_d(d, hi_cap) < n) return {hi_cap + 2, {}};
            int step = 2, probe = lo, fail_x = lo - 2, pass_x = -1;
            vector<int> pass_wit;
            while (probe <= hi_cap) {
                ++exact_calls;
                auto [ok, wit] = S.decide_d_ge(d, probe, n);
                if (ok) { pass_x = probe; pass_wit = std::move(wit); break; }
                fail_x = probe;
                if (probe == hi_cap) break;
                probe = min(hi_cap, probe + step);
                if (probe % 2 == 0) --probe;
                if (probe <= fail_x) probe = min(hi_cap, fail_x + 2);
                step <<= 1;
            }
            if (pass_x < 0) return {hi_cap + 2, {}};
            int l = fail_x + 2, r = pass_x;
            while (l < r) {
                int mid = l + ((r - l) / 2);
                if (mid % 2 == 0) --mid;
                if (mid < l) mid = l;
                ++exact_calls;
                auto [ok, wit] = S.decide_d_ge(d, mid, n);
                if (ok) { r = mid; pass_wit = std::move(wit); }
                else l = mid + 2;
            }
            return {r, std::move(pass_wit)};
        };

        vector<int> prim_d = {last_win_d, 210, 420, 30, 60, 42, 630, 840, 2310};
        vector<int> tried;
        for (int d : prim_d) {
            if (d <= 0 || find(tried.begin(), tried.end(), d) != tried.end()) continue;
            tried.push_back(d);
            int cap = min(XMAX, U - 2);
            auto [res_x, wit] = find_min_x_for_d(d, x_lo, cap);
            if (res_x <= cap) { U = res_x; best_d = d; best_wit = std::move(wit); if (U == x_lo) break; }
        }
        int x_chk = min(XMAX, U - 2);
        if (x_chk >= x_lo) {
            int psq = get_pi_sq(x_chk);
            for (int d = 2; d <= x_chk - 3; d += 2) {
                if (find(tried.begin(), tried.end(), d) != tried.end()) continue;
                if (get_P2(d, x_chk) + psq < n) continue;
                if (S.upper_bound_d(d, x_chk) < n) continue;
                ++exact_calls;
                auto [ok, wit] = S.decide_d_ge(d, x_chk, n);
                if (ok) {
                    auto [res_x, bwit] = find_min_x_for_d(d, x_lo, x_chk);
                    if (res_x < U) {
                        U = res_x; best_d = d; best_wit = std::move(bwit);
                        x_chk = min(XMAX, U - 2);
                        if (x_chk < x_lo) break;
                        psq = get_pi_sq(x_chk);
                    }
                }
            }
        }
        if (U > XMAX) break;
        n_max = n;
        L_val[n] = U;
        L_d[n] = best_d;
        sort(best_wit.begin(), best_wit.end());
        L_wit[n] = std::move(best_wit);
        x_prev = U;
        last_win_d = best_d;
        if (n % 100 == 0 || n == 442 || n == N_STOP) {
            cerr << "PROG n=" << n << " L=" << U << " d=" << best_d
                 << " calls=" << exact_calls << " bb=" << bb_solved << " fb=" << fb_solved
                 << " s=" << fixed << setprecision(1)
                 << chrono::duration<double>(chrono::steady_clock::now() - t0).count() << "\n" << flush;
        }
    }

    auto t1 = chrono::steady_clock::now();
    u64 fnv = 14695981039346656037ULL;
    for (int k = 2; k <= n_max; ++k) {
        fnv ^= ((u64)k << 32) | (u64)L_val[k];
        fnv *= 1099511628211ULL;
    }
    cout << "ENGINE=A_KERN_BB XMAX=" << XMAX << " T_2=" << n_max
         << " exact_calls=" << exact_calls << " bb_solved=" << bb_solved << " fb_solved=" << fb_solved
         << " max_kernel=" << max_kernel_seen
         << " HASH=" << hex << setw(16) << setfill('0') << fnv << dec
         << " elapsed_s=" << fixed << setprecision(3)
         << chrono::duration<double>(t1 - t0).count() << "\n";
    for (int k = 2; k <= n_max; ++k) {
        cout << "L " << k << " " << L_val[k] << " " << L_d[k] << "\n";
    }
    // Print compact witnesses for milestone n's (and n_max!)
    for (int k : {2, 10, 40, 100, 156, 200, 300, 442, 500, 600, 700, 800, 900, 1000}) {
        if (k <= n_max) {
            cout << "WIT " << k << " " << L_val[k] << " " << L_d[k];
            for (int v : L_wit[k]) cout << " " << v;
            cout << "\n";
        }
    }
    if (n_max != 1000 && n_max > 442) {
        cout << "WIT " << n_max << " " << L_val[n_max] << " " << L_d[n_max];
        for (int v : L_wit[n_max]) cout << " " << v;
        cout << "\n";
    }
    return 0;
}
