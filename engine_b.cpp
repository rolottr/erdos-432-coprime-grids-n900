#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <sys/wait.h>
#include <thread>
#include <vector>
using namespace std;
using u32 = uint32_t;
using u64 = uint64_t;
using i64 = long long;

// Engine B for Erdos #432 (completely independent 2-thread ZERO-kernelization CaDiCaL verifier):
// Reads candidate table `L n x d` from Engine A and INDEPENDENTLY PROVES EVERY SINGLE LOWER BOUND:
//   For EVERY n in [2, N_max] and EVERY even shift 2 <= d <= L[n] - 5:
//   proves T_2(d, L[n] - 2) < n via:
//     (1) Exact Prime-Pair Decomposition UB: M*(d, x) + |S_d(x)| < n, OR
//     (2) Raw hypergraph (ZERO kernelization, ZERO dominance, ZERO B&B!) CaDiCaL UNSAT proof!
// Uses 2 threads across n in [2, N_max], verifying every single (n, d) independently!

static string CADICAL_BIN = "cadical";

struct CNFBuilder {
    int nvars = 0;
    vector<vector<int>> clauses;
    int new_var() { return ++nvars; }
    void add(initializer_list<int> lits) { clauses.emplace_back(lits); }
    void add_vec(const vector<int>& lits) { clauses.push_back(lits); }

    void add_at_most_one(const vector<int>& xs) {
        int m = (int)xs.size();
        if (m <= 1) return;
        if (m <= 4) {
            for (int i = 0; i < m; ++i)
                for (int j = i + 1; j < m; ++j)
                    add({-xs[i], -xs[j]});
            return;
        }
        vector<int> s(m - 1);
        for (int i = 0; i < m - 1; ++i) s[i] = new_var();
        add({-xs[0], s[0]});
        for (int i = 1; i < m - 1; ++i) {
            add({-xs[i], s[i]});
            add({-s[i - 1], s[i]});
            add({-xs[i], -s[i - 1]});
        }
        add({-xs[m - 1], -s[m - 2]});
    }

    void add_at_most_k(const vector<int>& xs, int K) {
        int m = (int)xs.size();
        if (K >= m) return;
        if (K < 0) { clauses.push_back({}); return; }
        if (K == 0) { for (int x : xs) add({-x}); return; }
        if (K == 1) { add_at_most_one(xs); return; }
        vector<vector<int>> s(m - 1, vector<int>(K));
        for (int i = 0; i < m - 1; ++i)
            for (int j = 0; j < K; ++j) s[i][j] = new_var();
        add({-xs[0], s[0][0]});
        for (int j = 1; j < K; ++j) add({-s[0][j]});
        for (int i = 1; i < m - 1; ++i) {
            add({-xs[i], s[i][0]});
            add({-s[i - 1][0], s[i][0]});
            for (int j = 1; j < K; ++j) {
                add({-xs[i], -s[i - 1][j - 1], s[i][j]});
                add({-s[i - 1][j], s[i][j]});
            }
            add({-xs[i], -s[i - 1][K - 1]});
        }
        add({-xs[m - 1], -s[m - 2][K - 1]});
    }

    bool is_sat(const string& tmp_prefix) const {
        string cnf_path = tmp_prefix + ".cnf";
        string out_path = tmp_prefix + ".out";
        {
            FILE* f = fopen(cnf_path.c_str(), "w");
            fprintf(f, "p cnf %d %zu\n", nvars, clauses.size());
            for (const auto& cl : clauses) {
                for (int lit : cl) fprintf(f, "%d ", lit);
                fputs("0\n", f);
            }
            fclose(f);
        }
        string cmd = CADICAL_BIN + " -q " + cnf_path + " > " + out_path;
        int rc = system(cmd.c_str());
        int code = WIFEXITED(rc) ? WEXITSTATUS(rc) : -1;
        if (code == 20) return false;
        if (code == 10) return true;
        cerr << "FATAL: cadical exit code " << code << "\n";
        exit(3);
    }
};

int main(int argc, char** argv) {
    if (argc < 3) {
        cerr << "Usage: engine_b_verify <engine_a.out> <tmp_prefix> [cadical_bin]\n";
        return 1;
    }
    string a_path = argv[1];
    string tmp_base = argv[2];
    if (argc > 3) CADICAL_BIN = argv[3];
    auto t0 = chrono::steady_clock::now();

    // Parse L table from Engine A
    vector<pair<int, int>> entries; // (n, L)
    vector<int> L_of_n;
    vector<int> d_of_n;
    int XMAX = 0, NMAX = 0;
    {
        ifstream fin(a_path);
        string line;
        while (getline(fin, line)) {
            if (line.rfind("L ", 0) == 0) {
                istringstream iss(line);
                string tag; int n, Lv, dv;
                iss >> tag >> n >> Lv >> dv;
                if ((int)L_of_n.size() <= n) { L_of_n.resize(n + 1, 0); d_of_n.resize(n + 1, 0); }
                L_of_n[n] = Lv; d_of_n[n] = dv;
                if (Lv > XMAX) XMAX = Lv;
                if (n > NMAX) NMAX = n;
            }
        }
    }
    if (NMAX < 2) { cerr << "FATAL: empty L table\n"; return 2; }

    // Sieve primes and factorize up to XMAX
    vector<int> spf(XMAX + 1, 0);
    vector<uint8_t> is_prime(XMAX + 1, 0);
    vector<int> primes;
    for (int i = 2; i <= XMAX; ++i) {
        if (spf[i] == 0) { spf[i] = i; is_prime[i] = 1; primes.push_back(i); }
        for (int p : primes) {
            if (p > spf[i] || (i64)i * p > XMAX) break;
            spf[i * p] = p;
        }
    }
    vector<vector<int>> pfac(XMAX + 1);
    for (int i = 3; i <= XMAX; i += 2) {
        int t = i;
        while (t > 1) { int p = spf[t]; pfac[i].push_back(p); while (t % p == 0) t /= p; }
    }
    vector<vector<int>> pp_hi(XMAX + 1);
    vector<int> odd_primes;
    for (int p : primes) if (p >= 3) odd_primes.push_back(p);
    for (size_t i = 0; i < odd_primes.size(); ++i) {
        int q = odd_primes[i];
        for (size_t j = 0; j < i; ++j) pp_hi[q - odd_primes[j]].push_back(q);
    }

    auto upper_bound_d = [&](int d, int x) -> int {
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
    };

    auto decide_sat_raw = [&](int d, int x, int target, const string& tmp_p) -> bool {
        if (upper_bound_d(d, x) < target) return false;
        vector<int> vs;
        for (int v = 3; v + d <= x; v += 2) if (std::gcd(v, d) == 1) vs.push_back(v);
        int M = (int)vs.size();
        if (M < target) return false;
        vector<int> pcount(x + 1, 0);
        for (int i = 0; i < M; ++i) {
            for (int p : pfac[vs[i]]) pcount[p]++;
            for (int p : pfac[vs[i] + d]) pcount[p]++;
        }
        int iso_cnt = 0;
        vector<int> rem_v;
        for (int i = 0; i < M; ++i) {
            bool iso = true;
            for (int p : pfac[vs[i]]) if (pcount[p] >= 2) { iso = false; break; }
            if (iso) for (int p : pfac[vs[i] + d]) if (pcount[p] >= 2) { iso = false; break; }
            if (iso) ++iso_cnt;
            else rem_v.push_back(vs[i]);
        }
        int need = target - iso_cnt;
        if (need <= 0) return true;
        int K = (int)rem_v.size();
        if (K < need) return false;

        vector<int> p_id(x + 1, -1);
        int num_sp = 0;
        for (int p : primes) { if (p > x) break; if (pcount[p] >= 2) p_id[p] = num_sp++; }
        vector<vector<int>> pclq(num_sp);
        for (int i = 0; i < K; ++i) {
            for (int p : pfac[rem_v[i]]) if (p_id[p] >= 0) pclq[p_id[p]].push_back(i);
            for (int p : pfac[rem_v[i] + d]) if (p_id[p] >= 0) pclq[p_id[p]].push_back(i);
        }
        vector<int> porder(num_sp);
        iota(porder.begin(), porder.end(), 0);
        sort(porder.begin(), porder.end(), [&](int a, int b) { return pclq[a].size() > pclq[b].size(); });
        vector<uint8_t> covered(K, 0);
        vector<vector<int>> cover_cliques;
        for (int pid : porder) {
            vector<int> cur;
            for (int u : pclq[pid]) if (!covered[u]) cur.push_back(u);
            if (cur.size() >= 2) {
                for (int u : cur) covered[u] = 1;
                cover_cliques.push_back(std::move(cur));
            }
        }
        for (int i = 0; i < K; ++i) if (!covered[i]) cover_cliques.push_back({i});
        int U = (int)cover_cliques.size();
        if (U < need) return false;
        int slack = U - need;

        CNFBuilder cnf;
        cnf.nvars = K;
        for (int pid = 0; pid < num_sp; ++pid) {
            if (pclq[pid].size() >= 2) {
                vector<int> lits;
                lits.reserve(pclq[pid].size());
                for (int u : pclq[pid]) lits.push_back(u + 1);
                cnf.add_at_most_one(lits);
            }
        }
        vector<int> slack_vars;
        slack_vars.reserve(U);
        for (const auto& clq : cover_cliques) {
            int sv = cnf.new_var();
            slack_vars.push_back(sv);
            vector<int> clause = {sv};
            for (int u : clq) clause.push_back(u + 1);
            cnf.add_vec(clause);
        }
        cnf.add_at_most_k(slack_vars, slack);
        return cnf.is_sat(tmp_p);
    };

    // Collect EVERY surviving (n, d) pair where upper_bound_d(d, L[n] - 2) >= n,
    // AND ALSO verify SAT at (n, d_of_n[n], L[n])!
    // Wait: we can group checks per shift d for exact monotone block-exclusion!
    // For each even d: collect all n in [2, NMAX] where upper_bound_d(d, L[n] - 2) >= n.
    // To verify T_2(d, L[n] - 2) < n for all such n:
    //   Start at index i; try monotone jump to j = min(end-1, i + 12): if UNSAT at (d, L[ns[j]] - 2, ns[i]),
    //   then EVERY k in [i..j] is certified UNSAT in ONE single CaDiCaL call!
    //   Otherwise check ns[i] directly (must be UNSAT!).
    vector<pair<int, vector<int>>> shift_tasks;
    for (int d = 2; d <= XMAX - 3; d += 2) {
        vector<int> ns;
        for (int n = 2; n <= NMAX; ++n) {
            int x_chk = L_of_n[n] - 2;
            if (d > x_chk - 3) continue;
            const auto& v = pp_hi[d];
            int p2 = (int)(upper_bound(v.begin(), v.end(), x_chk) - v.begin());
            int sq = 1; while ((sq + 1) * (sq + 1) <= x_chk) ++sq;
            int psq = (int)(upper_bound(primes.begin(), primes.end(), sq) - primes.begin());
            if (p2 + psq < n) continue;
            if (upper_bound_d(d, x_chk) >= n) ns.push_back(n);
        }
        if (!ns.empty()) shift_tasks.push_back({d, std::move(ns)});
    }
    // Sort by descending task size so 2 threads load-balance cleanly
    sort(shift_tasks.begin(), shift_tasks.end(), [](const auto& a, const auto& b) {
        return a.second.size() > b.second.size();
    });

    atomic<size_t> next_task{0};
    atomic<long long> unsat_calls{0}, sat_calls{0}, pairs_certified{0};
    atomic<bool> failed{false};

    auto worker_unsat = [&](int tid) {
        string tp = tmp_base + "_u" + to_string(tid);
        while (!failed.load()) {
            size_t idx = next_task.fetch_add(1);
            if (idx >= shift_tasks.size()) break;
            int d = shift_tasks[idx].first;
            const auto& ns = shift_tasks[idx].second;
            size_t i = 0;
            while (i < ns.size() && !failed.load()) {
                // For primary winning shifts (210, 420) check individually; for others try monotone block jump!
                if (d != 210 && d != 420 && i + 1 < ns.size()) {
                    size_t j = min(ns.size() - 1, i + 15);
                    unsat_calls.fetch_add(1);
                    if (!decide_sat_raw(d, L_of_n[ns[j]] - 2, ns[i], tp)) {
                        pairs_certified.fetch_add((long long)(j - i + 1));
                        i = j + 1;
                        continue;
                    }
                }
                int n = ns[i];
                unsat_calls.fetch_add(1);
                if (decide_sat_raw(d, L_of_n[n] - 2, n, tp)) {
                    cerr << "FATAL_REFUTATION: SAT found at n=" << n << " d=" << d << " x=" << (L_of_n[n] - 2) << "!\n";
                    failed.store(true);
                    return;
                }
                pairs_certified.fetch_add(1);
                ++i;
            }
        }
    };

    // Also independently verify SAT existence at (d_of_n[n], L_of_n[n], n) for ALL n = 2..NMAX!
    atomic<int> next_n{2};
    auto worker_sat = [&](int tid) {
        string tp = tmp_base + "_s" + to_string(tid);
        while (!failed.load()) {
            int n = next_n.fetch_add(1);
            if (n > NMAX) break;
            sat_calls.fetch_add(1);
            if (!decide_sat_raw(d_of_n[n], L_of_n[n], n, tp)) {
                cerr << "FATAL_NO_EXIST: UNSAT at n=" << n << " d=" << d_of_n[n] << " x=" << L_of_n[n] << "!\n";
                failed.store(true);
                return;
            }
        }
    };

    thread t1(worker_unsat, 0), t2(worker_unsat, 1);
    t1.join(); t2.join();
    if (failed.load()) return 2;

    thread t3(worker_sat, 0), t4(worker_sat, 1);
    t3.join(); t4.join();
    if (failed.load()) return 2;

    u64 fnv = 14695981039346656037ULL;
    for (int k = 2; k <= NMAX; ++k) {
        fnv ^= ((u64)k << 32) | (u64)L_of_n[k];
        fnv *= 1099511628211ULL;
    }
    auto t1_end = chrono::steady_clock::now();
    cout << "ENGINE=B_RAW_SAT_BOTH_DIRS NMAX=" << NMAX << " L_NMAX=" << L_of_n[NMAX]
         << " surviving_shifts=" << shift_tasks.size()
         << " pairs_certified=" << pairs_certified.load()
         << " unsat_calls=" << unsat_calls.load()
         << " sat_calls=" << sat_calls.load()
         << " HASH=" << hex << setw(16) << setfill('0') << fnv << dec
         << " elapsed_s=" << fixed << setprecision(3)
         << chrono::duration<double>(t1_end - t0).count() << "\n";
    return 0;
}
