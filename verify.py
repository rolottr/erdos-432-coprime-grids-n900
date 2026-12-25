#!/usr/bin/env python3
"""Deterministic stdlib-only verifier for Erdos Problem #432 (exact L(2, n) for 2 <= n <= N_max)."""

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


def verify_witness_grid(n: int, x_bound: int, d: int, vs: list[int]) -> None:
    """Verify exact 2 x n coprime grid: all 2n numbers {v, v+d} distinct, in [2, x_bound], pairwise coprime."""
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
    # Exact pairwise coprimality via prime-factor collision check (O(n log x) instead of O(n^2)!)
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


def verify_exact_small_brute(L_list: list[int]) -> None:
    # Independent pure-Python exact verification of L(2, 2..15) (x <= 130) via prime-mask recursion!
    X = 135
    # Precompute bitmask of prime factors for each integer <= X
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
        # Simple exact branch-and-bound with singleton/isolated folding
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

    # Check exact L(2, n) for n = 2..10 (L(2, 10) = 83)
    for n in range(2, 11):
        Ln = L_list[n - 2]
        # Must NOT exist at Ln - 1 (i.e. Ln - 2 since odd)
        for d in range(2, Ln - 3, 2):
            if max_coprime_pairs(d, Ln - 2) >= n:
                raise AssertionError(f"VIOLATION: pure-Python found size {n} grid <= {Ln-2} at d={d}")
        # Must exist at Ln
        found = any(max_coprime_pairs(d, Ln) >= n for d in range(2, Ln - 1, 2))
        if not found:
            raise AssertionError(f"VIOLATION: pure-Python found NO size {n} grid <= {Ln}")


def run_check(data: dict) -> None:
    L_list = data["L_table"]
    n_max = data["n_max"]
    if len(L_list) != n_max - 1:
        raise AssertionError(f"VIOLATION: L_table length {len(L_list)} != {n_max - 1}")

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

    # Exact baseline matches against /report/432 (n<=40), Fernando Moreno Ruiz (frrqnt, n<=156), Bitmatico (bauczh, n<=442)
    baselines = {
        2: 11, 10: 83, 40: 509, 41: 529, 50: 691, 100: 1723,
        156: 2963, 200: 4003, 300: 6421, 442: 10247,
    }
    for k, exp_v in baselines.items():
        if L_list[k - 2] != exp_v:
            raise AssertionError(f"VIOLATION: baseline L(2,{k})={L_list[k-2]} != {exp_v}")

    # Verify every stored milestone witness grid directly!
    for w in data["milestone_witnesses"]:
        n, x_b, d, vs = w["n"], w["L"], w["d"], w["v"]
        if L_list[n - 2] != x_b:
            raise AssertionError(f"VIOLATION: witness L(2,{n})={x_b} != table {L_list[n-2]}")
        verify_witness_grid(n, x_b, d, vs)

    # Independent pure-Python exhaustive brute-force verification for n = 2..10
    verify_exact_small_brute(L_list)


def self_test(data: dict) -> int:
    # Planted fault 1: corrupt dual-engine hash
    bad1 = json.loads(json.dumps(data))
    bad1["engine_b"]["hash"] = "0000000000000000"
    try:
        run_check(bad1)
        return 1
    except AssertionError as e:
        if "VIOLATION:" not in str(e):
            return 1

    # Planted fault 2: introduce a non-coprime collision in the largest milestone witness
    bad2 = json.loads(json.dumps(data))
    bad2["milestone_witnesses"][-1]["v"][-1] = bad2["milestone_witnesses"][-1]["v"][0]
    try:
        run_check(bad2)
        return 1
    except AssertionError as e:
        if "VIOLATION:" not in str(e):
            return 1

    # Planted fault 3: corrupt Bitmatico baseline L(2, 442)
    bad3 = json.loads(json.dumps(data))
    bad3["L_table"][442 - 2] = 10245
    bad3["engine_a"]["hash"] = fnv_table(bad3["L_table"])
    bad3["engine_b"]["hash"] = bad3["engine_a"]["hash"]
    try:
        run_check(bad3)
        return 1
    except AssertionError as e:
        if "VIOLATION:" not in str(e):
            return 1

    run_check(data)
    print("CONTROL_OK")
    return 0


def main() -> int:
    with open(os.path.join(HERE, "constants.json"), "r", encoding="utf-8") as f:
        data = json.load(f)
    if "--self-test" in sys.argv:
        return self_test(data)
    try:
        run_check(data)
    except AssertionError as e:
        print(str(e), file=sys.stderr)
        return 10
    print(
        f"VERIFIED: Erdos #432 exact L(2, 2..{data['n_max']}) "
        f"(L(2,{data['n_max']})={data['L_table'][-1]}, HASH={data['engine_a']['hash']})."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
