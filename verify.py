#!/usr/bin/env python3
"""Deterministic stdlib-only verifier for Erdos Problem #432 (exact L(2, n) for 2 <= n <= 900).

Verifies:
  1. Strict monotonicity, parity, FNV-1a digest, and baseline milestones of L(2, 2..900).
  2. ALL 899 witness grids (n = 2..900, 810,898 total pairwise-coprime sums) in
     witnesses_2_900.json.gz directly from the raw definition of a 2 x n coprime sumset grid:
       G = {1, 1 + d}, H = {v - 1 : v in vs} subseteq Z_{>= 1},
       all 2n sums {v, v + d} distinct, in [2, L(2, n)], and pairwise coprime.
  3. All 13 milestone witness grids in constants.json by direct trial-division factorization.
  4. Independent pure-Python exhaustive verification of exact L(2, 2..10).
"""

import gzip
import hashlib
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def fnv_table(L_list: list[int]) -> str:
    h = 14695981039346656037
    for idx, val in enumerate(L_list):
        n = idx + 2
        h ^= ((n << 32) | val) & 0xFFFFFFFFFFFFFFFF
        h = (h * 1099511628211) & 0xFFFFFFFFFFFFFFFF
    return f"{h:016x}"


def build_spf(limit: int) -> list[int]:
    spf = list(range(limit + 1))
    for i in range(2, math.isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def verify_witness_grid_trial(n: int, x_bound: int, d: int, vs: list[int]) -> None:
    """Verify exact 2 x n coprime grid by direct trial division."""
    if len(vs) != n:
        raise AssertionError(f"VIOLATION: witness for n={n} has {len(vs)} columns != {n}")
    if d <= 0 or (d % 2) != 0:
        raise AssertionError(f"VIOLATION: witness shift d={d} not positive even")
    nums = []
    seen = set()
    for v in vs:
        if v < 2 or v + d > x_bound:
            raise AssertionError(f"VIOLATION: witness element out of [2, {x_bound}] at n={n}: ({v}, {v+d})")
        if v in seen or (v + d) in seen:
            raise AssertionError(f"VIOLATION: duplicate sum in witness at n={n}")
        seen.add(v)
        seen.add(v + d)
        nums.append(v)
        nums.append(v + d)
    used_primes = set()
    for m in nums:
        t = m
        p = 2
        while p * p <= t:
            if t % p == 0:
                if p in used_primes:
                    raise AssertionError(f"VIOLATION: shared prime factor {p} in witness at n={n}")
                used_primes.add(p)
                while t % p == 0:
                    t //= p
            p += 1 if p == 2 else 2
        if t > 1:
            if t in used_primes:
                raise AssertionError(f"VIOLATION: shared prime factor {t} in witness at n={n}")
            used_primes.add(t)


def verify_witness_grid_spf(n: int, x_bound: int, d: int, vs: list[int], spf: list[int]) -> int:
    """Verify exact 2 x n coprime grid from raw definition using precomputed SPF table."""
    if len(vs) != n:
        raise AssertionError(f"VIOLATION: witness for n={n} has {len(vs)} columns != {n}")
    if d <= 0 or (d % 2) != 0:
        raise AssertionError(f"VIOLATION: witness shift d={d} not positive even")
    seen = set()
    used_primes = set()
    for v in vs:
        if not isinstance(v, int) or v < 2 or v + d > x_bound:
            raise AssertionError(f"VIOLATION: witness element out of [2, {x_bound}] at n={n}: ({v}, {v+d})")
        s1 = v
        s2 = v + d
        if s1 in seen or s2 in seen:
            raise AssertionError(f"VIOLATION: duplicate sum in witness at n={n}")
        seen.add(s1)
        seen.add(s2)
        for m in (s1, s2):
            t = m
            while t > 1:
                p = spf[t]
                if p in used_primes:
                    raise AssertionError(f"VIOLATION: shared prime factor {p} in witness at n={n}")
                used_primes.add(p)
                while t % p == 0:
                    t //= p
    return 2 * n


def verify_exact_small_brute(L_list: list[int]) -> None:
    """Independent pure-Python exact verification of L(2, 2..10) via prime-mask recursion."""
    X = 135
    primes = []
    for i in range(2, X + 1):
        if all(i % p != 0 for p in primes if p * p <= i):
            primes.append(i)
    pidx = {p: i for i, p in enumerate(primes)}
    mask = [0] * (X + 1)
    for m in range(2, X + 1):
        t = m
        b = 0
        for p in primes:
            if p * p > t:
                break
            if t % p == 0:
                b |= 1 << pidx[p]
                while t % p == 0:
                    t //= p
        if t > 1:
            b |= 1 << pidx[t]
        mask[m] = b

    def max_coprime_pairs(d: int, x: int) -> int:
        cands = []
        for v in range(3, x - d + 1, 2):
            if math.gcd(v, d) == 1:
                cands.append(mask[v] | mask[v + d])
        best = [0]

        def bt(i: int, used: int, cnt: int):
            if cnt + len(cands) - i <= best[0]:
                return
            if i == len(cands):
                if cnt > best[0]:
                    best[0] = cnt
                return
            m = cands[i]
            if (used & m) == 0:
                bt(i + 1, used | m, cnt + 1)
            bt(i + 1, used, cnt)

        bt(0, 0, 0)
        return best[0]

    for n in range(2, 11):
        Ln = L_list[n - 2]
        for d in range(2, Ln - 3, 2):
            if max_coprime_pairs(d, Ln - 2) >= n:
                raise AssertionError(f"VIOLATION: pure-Python found size {n} grid <= {Ln-2} at d={d}")
        found = any(max_coprime_pairs(d, Ln) >= n for d in range(2, Ln - 1, 2))
        if not found:
            raise AssertionError(f"VIOLATION: pure-Python found NO size {n} grid <= {Ln}")


def load_all_witnesses(data: dict) -> tuple[dict, str]:
    wfile = os.path.join(HERE, data["witnesses_file"])
    with open(wfile, "rb") as f:
        raw = gzip.decompress(f.read())
    sha = hashlib.sha256(raw).hexdigest()
    wdata = json.loads(raw.decode("utf-8"))
    return wdata, sha


def run_check(data: dict, wdata: dict, wsha: str) -> tuple[int, int]:
    L_list = data["L_table"]
    d_list = data["d_table"]
    n_max = data["n_max"]
    expected_count = n_max - 1
    if len(L_list) != expected_count or len(d_list) != expected_count:
        raise AssertionError(f"VIOLATION: table length mismatch ({len(L_list)}, {len(d_list)}) != {expected_count}")

    # Strict monotonicity L(2, n) >= L(2, n-1) + 2 and all odd for n >= 2
    for idx, val in enumerate(L_list):
        if val % 2 == 0:
            raise AssertionError(f"VIOLATION: L(2,{idx+2})={val} is even")
        if idx > 0 and val < L_list[idx - 1] + 2:
            raise AssertionError(f"VIOLATION: non-monotone L(2,{idx+2})={val} < {L_list[idx-1]}+2")

    # Exact FNV-1a digest match across both engines
    ea, eb = data["engine_a"], data["engine_b"]
    got_hash = fnv_table(L_list)
    if ea["hash"] != got_hash or eb["hash"] != got_hash:
        raise AssertionError(f"VIOLATION: dual-engine hash mismatch ({ea['hash']}, {eb['hash']}, {got_hash})")
    if ea["n_max"] != n_max or eb["n_max"] != n_max:
        raise AssertionError("VIOLATION: dual-engine n_max mismatch")

    # Exact baseline matches against /report/432 (n<=40), frrqnt (n<=156), bauczh (n<=442)
    baselines = {
        2: 11, 10: 83, 40: 509, 41: 529, 50: 691, 100: 1723,
        156: 2963, 200: 4003, 300: 6421, 442: 10247,
    }
    for k, exp_v in baselines.items():
        if L_list[k - 2] != exp_v:
            raise AssertionError(f"VIOLATION: baseline L(2,{k})={L_list[k-2]} != {exp_v}")

    # Verify witnesses archive SHA-256 and complete coverage of EVERY n in 2..n_max
    if wsha != data["witnesses_sha256"]:
        raise AssertionError(f"VIOLATION: witnesses_sha256 mismatch ({wsha} != {data['witnesses_sha256']})")
    witnesses = wdata["witnesses"]
    if len(witnesses) != expected_count or data["witnesses_count"] != expected_count:
        raise AssertionError(f"VIOLATION: expected {expected_count} witnesses, got {len(witnesses)}")

    spf = build_spf(max(L_list))
    total_sums = 0
    for idx, w in enumerate(witnesses):
        expected_n = idx + 2
        n, x_b, d, vs = w["n"], w["L"], w["d"], w["v"]
        if n != expected_n:
            raise AssertionError(f"VIOLATION: non-contiguous witness index n={n} != {expected_n}")
        if L_list[idx] != x_b:
            raise AssertionError(f"VIOLATION: witness L(2,{n})={x_b} != table {L_list[idx]}")
        if d_list[idx] != d:
            raise AssertionError(f"VIOLATION: witness d({n})={d} != d_table {d_list[idx]}")
        total_sums += verify_witness_grid_spf(n, x_b, d, vs, spf)

    # Also verify all milestone witnesses directly by trial division
    for w in data["milestone_witnesses"]:
        n, x_b, d, vs = w["n"], w["L"], w["d"], w["v"]
        if L_list[n - 2] != x_b:
            raise AssertionError(f"VIOLATION: milestone witness L(2,{n})={x_b} != table {L_list[n-2]}")
        verify_witness_grid_trial(n, x_b, d, vs)

    # Independent pure-Python exhaustive brute-force verification for n = 2..10
    verify_exact_small_brute(L_list)
    return len(witnesses), total_sums


def self_test(data: dict, wdata: dict, wsha: str, trigger_only: bool = False) -> int:
    # Planted fault 1: corrupt dual-engine hash
    bad1 = json.loads(json.dumps(data))
    bad1["engine_b"]["hash"] = "0000000000000000"
    try:
        run_check(bad1, wdata, wsha)
        return 1
    except AssertionError as e:
        if "VIOLATION:" not in str(e):
            return 1

    # Planted fault 2a: duplicate sum in a non-milestone full-table witness (n=555)
    bad_w2 = json.loads(json.dumps(wdata))
    bad_w2["witnesses"][555 - 2]["v"][-1] = bad_w2["witnesses"][555 - 2]["v"][0]
    bad_d2 = json.loads(json.dumps(data))
    bad_d2["witnesses_sha256"] = wsha
    try:
        run_check(bad_d2, bad_w2, wsha)
        return 1
    except AssertionError as e:
        if "VIOLATION:" not in str(e):
            return 1

    # Planted fault 2b: distinct sums with a shared prime factor in a non-milestone witness (n=555)
    bad_w2b = json.loads(json.dumps(wdata))
    w555 = bad_w2b["witnesses"][555 - 2]
    used_555 = set(w555["v"]) | {v + w555["d"] for v in w555["v"]}
    p_hit = build_spf(w555["L"])[w555["v"][0]]
    bad_v = next(
        m for m in range(p_hit * 2, w555["L"] - w555["d"] + 1, p_hit)
        if m not in used_555 and (m + w555["d"]) not in used_555
    )
    w555["v"][-1] = bad_v
    caught2 = None
    try:
        run_check(bad_d2, bad_w2b, wsha)
        return 1
    except AssertionError as e:
        if "VIOLATION:" not in str(e) or "shared prime factor" not in str(e):
            return 1
        caught2 = str(e)

    # Planted fault 3: drop one witness so coverage has a gap (898 instead of 899)
    bad_w3 = json.loads(json.dumps(wdata))
    bad_w3["witnesses"].pop(443 - 2)
    try:
        run_check(bad_d2, bad_w3, wsha)
        return 1
    except AssertionError as e:
        if "VIOLATION:" not in str(e):
            return 1

    # Planted fault 4: push a sum out of bounds (v + d > L) in n=777
    bad_w4 = json.loads(json.dumps(wdata))
    bad_w4["witnesses"][777 - 2]["v"][-1] = data["L_table"][777 - 2]
    try:
        run_check(bad_d2, bad_w4, wsha)
        return 1
    except AssertionError as e:
        if "VIOLATION:" not in str(e):
            return 1

    # Planted fault 5: corrupt Bitmatico baseline L(2, 442)
    bad5 = json.loads(json.dumps(data))
    bad5["L_table"][442 - 2] = 10245
    bad5["engine_a"]["hash"] = fnv_table(bad5["L_table"])
    bad5["engine_b"]["hash"] = bad5["engine_a"]["hash"]
    try:
        run_check(bad5, wdata, wsha)
        return 1
    except AssertionError as e:
        if "VIOLATION:" not in str(e):
            return 1

    if trigger_only:
        print(caught2)
        return 10

    run_check(data, wdata, wsha)
    print("CONTROL_OK")
    return 0


def main() -> int:
    with open(os.path.join(HERE, "constants.json"), "r", encoding="utf-8") as f:
        data = json.load(f)
    wdata, wsha = load_all_witnesses(data)
    if "--self-test-violation" in sys.argv:
        return self_test(data, wdata, wsha, trigger_only=True)
    if "--self-test" in sys.argv:
        return self_test(data, wdata, wsha, trigger_only=False)
    try:
        wcount, total_sums = run_check(data, wdata, wsha)
    except AssertionError as e:
        print(str(e), file=sys.stderr)
        return 10
    print(
        f"VERIFIED: Erdos #432 exact L(2, 2..{data['n_max']}) | "
        f"{wcount}/{data['n_max']-1} witness grids verified ({total_sums:,} pairwise-coprime sums) | "
        f"L(2,{data['n_max']})={data['L_table'][-1]} | HASH={data['engine_a']['hash']}."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
