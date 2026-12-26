# Erdős Problem #432 — Dual-Verified Exact Two-Row Coprime Sumset Grid Thresholds $L(2, n)$ through $n = 900$

A dual-verified exact computational partial result for [Erdős Problem #432](https://www.erdosproblems.com/432), extending Bitmatico's verified two-row threshold table (`bauczh`, $n \le 442$, $L(2, 442) = 10{,}247$) by **2.04×** in $n$ (**2.42×** in $x$) and the EPAD working report (`/report/432`, $n \le 40$) by **22.5×** to **$n = 900$** ($L(2, 900) = 24{,}841$). The asymptotic density question remains open.

## Problem Definition & Exact Reduction

A $2 \times n$ coprime grid with sums $\le x$ consists of sets $G = \{g_1, g_2\}, H = \{h_1, \dots, h_n\} \subset \mathbb{Z}_{\ge 1}$ such that all $2n$ sums $g_i + h_j \le x$ are distinct and pairwise coprime. Writing $d = g_2 - g_1 > 0$ and $v_j = g_1 + h_j \ge 2$, every grid for $n \ge 2$ has $d$ **even** (an odd shift produces one even number per pair, allowing at most one pair), every $v_j \ge 3$ odd with $\gcd(v_j, d) = 1$, and all $2n$ numbers $\{v_j, v_j + d\}$ pairwise coprime. Let $L(2, n)$ be the least $x$ admitting such a $2 \times n$ grid.

### Exact Prime-Pair Decomposition Upper Bound

For any even shift $d \ge 2$ and upper bound $x$, let $S_d(x) = \{q \le \sqrt{x} : q \text{ prime},\; q \nmid d\}$ and let $M^*(d, x)$ be the exact maximum vertex-disjoint matching size in the prime-step-$d$ path graph on primes $p \in (\sqrt{x}, x]$ with $p + d \le x$ also prime. Every valid pair $(v, v+d)$ either consists of two primes $> \sqrt{x}$ (at most $M^*(d, x)$ pairs) or contains a prime factor $q \in S_d(x)$ (at most $|S_d(x)|$ pairs):

$$T_2(d, x) \le M^*(d, x) + |S_d(x)|.$$

This exact bound eliminates over **99.9%** of all even shifts $d \le x - 3$ in microseconds (leaving only **12** surviving even shifts across the entire range $2 \le n \le 900$!).

## Key Results through $n = 900$

- **Exact baseline agreement:** Matches `/report/432` ($n \le 40$, $L(2, 40) = 509$), Fernando Moreno Ruiz (`frrqnt`, $n \le 156$, $L(2, 156) = 2{,}963$), and Bitmatico (`bauczh`, $n \le 442$, $L(2, 100) = 1{,}723$, $L(2, 200) = 4{,}003$, $L(2, 300) = 6{,}421$, $L(2, 442) = 10{,}247$) on every single entry.
- **Exact new frontier milestones ($443 \le n \le 900$):**

| $n$ | Exact $L(2, n)$ | Optimal Shift $d$ | Ratio $L(2, n) / n$ |
| ---: | ---: | ---: | ---: |
| `40` *(`/report/432`)* | `509` | `30` | `12.725` |
| `100` | `1,723` | `60` | `17.230` |
| `156` *(`frrqnt`)* | `2,963` | `210` | `18.994` |
| `200` | `4,003` | `210` | `20.015` |
| `300` | `6,421` | `210` | `21.403` |
| `442` *(`bauczh`)* | `10,247` | `210` | `23.183` |
| **`500`** *(new)* | **`12,107`** | `210` | `24.214` |
| **`600`** *(new)* | **`15,101`** | `210` | `25.168` |
| **`700`** *(new)* | **`18,257`** | `210` | `26.081` |
| **`800`** *(new)* | **`21,529`** | `210` | `26.911` |
| **`900`** *(new)* | **`24,841`** | **`420`** | `27.601` |

The full exact table `L(2, 2)` through `L(2, 900)` (899 exact values, `FNV-1a HASH = 1902d3ab87f7bb50`) and 13 milestone witnesses are stored in `constants.json`, and **explicit verified witness grids for all 899 values `n = 2..900`** (810,898 total pairwise-coprime grid sums, uncompressed SHA-256 `44ed58b8212c77cc...`) are stored in `witnesses_2_900.json.gz` (113 KB compressed).

## Dual Independent Verification

| Engine | Method | Stats | Runtime | Exact FNV-1a |
| --- | --- | --- | ---: | --- |
| `engine_a.cpp` | Exact Prime-Pair UB + full kernelization (simplicial folding + general subset dominance) + connected components + pure C++ Prime-Clique Slack-Branching MIS (with $O(K)$ Sinz fallback above 5,000 B&B nodes) | `7,524` exact calls (`2,061` pure B&B, `1,927` Sinz fallback) | `479.186 s` (1 core) | `1902d3ab87f7bb50` |
| `engine_b.cpp` | **Zero-kernelization** raw shared-prime hypergraph CaDiCaL both-directions verifier (Sinz sequential-counter `AtMostOne` + clique-cover slack `AtMostK` + exact monotone block-exclusion) | `12` surviving shifts, `556` lower-bound pairs certified (`606` UNSAT), `899` SAT existence proofs | `89.444 s` (2 cores) | `1902d3ab87f7bb50` |

## Quick Verification (< 1 s, Python stdlib only)

```sh
python3 verify.py
python3 verify.py --self-test
```

`verify.py` verifies strict monotonicity and parity of all 899 values `L(2, 2..900)`, checks the FNV-1a digest and all baseline milestones (`40, 100, 156, 200, 300, 442`), **directly verifies all 899 witness grids (`n = 2..900`, 810,898 pairwise-coprime sums)** in `witnesses_2_900.json.gz` from the raw grid definition (distinctness, bounds $2 \le v_j < v_j + d \le L(2, n)$, and pairwise coprimality of every grid), double-checks all 13 milestone witnesses by trial division, independently recomputes `L(2, 2..10)` by pure-Python exhaustive search, and passes planted-fault negative controls (`--self-test`, `--self-test-violation`).

## Credits

- **Bitmatico** (EPAD `bauczh`): Verified exact $L(2, n)$ through $n = 442$ ($L(2, 442) = 10{,}247$) and multi-row tables.
- **Fernando Moreno Ruiz** (EPAD `frrqnt`): Verified exact $L(2, n)$ through $n = 156$ ($L(2, 156) = 2{,}963$).
- **EPAD Working Report (`/report/432`)**: Two-row reduction, extension lemma, and exact table through $n = 40$ ($L(2, 40) = 509$).
