#!/usr/bin/env python3
"""
Positive and negative regression test suite for `verify_all.py`.

Runs with zero external dependencies under both `python3 -I tests/test_regression.py`
and `python3 -I -O tests/test_regression.py`, verifying:
  1. `verify_all.py` has zero `ast.Assert` nodes and zero floating-point literals/calls.
  2. Genuine Theorem 1 (r=7) and Theorem 2 (r=8) certificates PASS with expected counts
     and inclusive k = 1..500 finite spot-checks, including subprocess execution under
     `-I`, `-O`, and `-I -O`.
  3. All tampered / forged certificates are strictly REJECTED with `ValueError` even
     under `python3 -I -O`.
"""
import ast
import copy
import importlib.util
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
VERIFIER_PATH = ROOT / "verify_all.py"


def load_verifier_module():
    spec = importlib.util.spec_from_file_location("verify_all", VERIFIER_PATH)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Could not load {VERIFIER_PATH}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"REGRESSION FAILURE: {msg}")


def expect_reject(fn, label: str) -> None:
    try:
        fn()
    except ValueError:
        return
    raise RuntimeError(f"REGRESSION FAILURE: tampered case '{label}' was NOT rejected!")


def find_first_node(tree, target_kind: str):
    if isinstance(tree, list) and tree:
        if tree[0] == target_kind:
            return tree
        if tree[0] == "sp":
            for child in (tree[3], tree[4]):
                hit = find_first_node(child, target_kind)
                if hit is not None:
                    return hit
    return None


def find_first_rtree_leaf(rt):
    if isinstance(rt, list) and rt:
        if rt[0] == "rl":
            return rt
        if rt[0] == "rsp":
            for child in (rt[3], rt[4]):
                hit = find_first_rtree_leaf(child)
                if hit is not None:
                    return hit
    return None


def test_ast_hygiene() -> None:
    source = VERIFIER_PATH.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(VERIFIER_PATH))
    asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
    check(len(asserts) == 0, f"verify_all.py contains {len(asserts)} ast.Assert nodes")

    float_consts = [
        n for n in ast.walk(tree)
        if isinstance(n, ast.Constant) and isinstance(n.value, float)
    ]
    check(len(float_consts) == 0, f"verify_all.py contains {len(float_consts)} float literals")

    float_calls = [
        n for n in ast.walk(tree)
        if isinstance(n, ast.Call)
        and isinstance(n.func, ast.Name)
        and n.func.id == "float"
    ]
    check(len(float_calls) == 0, f"verify_all.py contains {len(float_calls)} float() calls")

    # Confirm N25 fix: no range(1, 500) remains and range(1, 501) is present twice.
    check("range(1, 500)" not in source, "Off-by-one range(1, 500) still present")
    check(source.count("range(1, 501)") == 2,
          f"Expected range(1, 501) twice (r=7 and r=8), found {source.count('range(1, 501)')}")


def test_positive_and_subprocesses(mod, certs: dict) -> None:
    s1 = mod.verify_theorem1_r7(certs["r7"])
    check(s1["iters"] == 7, f"Unexpected r7 iters: {s1['iters']}")
    check(s1["s1_leaves"] == 30 and s1["s1_corners"] == 240, f"Unexpected r7 s1 stats: {s1}")
    check(s1["sm_leaves"] == 32 and s1["sm_primal_corners"] == 256, f"Unexpected r7 sm stats: {s1}")
    check(s1["adapt_leaves"] == 908 and s1["rtree_leaves"] == 3002 and s1["rtree_prunes"] == 140,
          f"Unexpected r7 adapt stats: {s1}")
    check(s1["pruned_leaves"] == 59, f"Unexpected r7 prune count: {s1}")
    check(s1["spot_check_max_k"] == 500, f"Unexpected r7 spot_check_max_k: {s1}")

    s2 = mod.verify_theorem2_r8(certs["r8"])
    check(s2["iters"] == 4, f"Unexpected r8 iters: {s2['iters']}")
    check(s2["static_leaves"] == 450 and s2["static_corners"] == 3600, f"Unexpected r8 static stats: {s2}")
    check(s2["pruned_leaves"] == 29, f"Unexpected r8 prune count: {s2}")
    check(s2["spot_check_max_k"] == 500, f"Unexpected r8 spot_check_max_k: {s2}")

    for flags in (["-I"], ["-O"], ["-I", "-O"]):
        proc = subprocess.run(
            [sys.executable, *flags, str(VERIFIER_PATH)],
            capture_output=True,
            text=True,
            check=False,
        )
        check(proc.returncode == 0, f"verify_all.py failed under {flags}: {proc.stderr}")
        check("ALL ZERO-FLOAT EXACT VERIFICATIONS PASSED" in proc.stdout,
              f"Missing pass banner under {flags}")


def test_negative_r7(mod, base_r7: dict) -> int:
    count = 0

    # 1. Tampered alpha (A changed so A/S != 173/200)
    d = copy.deepcopy(base_r7)
    d["A"] += 1
    expect_reject(lambda: mod.verify_theorem1_r7(d), "r7 tampered alpha")
    count += 1

    # 2. Non-intersecting single-mask template
    d = copy.deepcopy(base_r7)
    d["s1_templates"][0] = [1, 2, 4]
    expect_reject(lambda: mod.verify_theorem1_r7(d), "r7 non-intersecting s1 template")
    count += 1

    # 3. Multi-mask template exceeding 9 masks in a single bin
    d = copy.deepcopy(base_r7)
    d["sm_templates"][0][0] = d["sm_templates"][0][0] + [15, 15, 15, 15]
    expect_reject(lambda: mod.verify_theorem1_r7(d), "r7 multi-mask >9 masks/bin")
    count += 1

    # 4. Multi-mask template failing P_i/Q_i intersection
    d = copy.deepcopy(base_r7)
    d["sm_templates"][0][0] = [1]
    d["sm_templates"][0][3] = [2]
    expect_reject(lambda: mod.verify_theorem1_r7(d), "r7 multi-mask disjoint P/Q masks")
    count += 1

    # 5. Broken run chain continuity between iterations
    d = copy.deepcopy(base_r7)
    d["iters"][1]["runs"][0][1] -= 1
    expect_reject(lambda: mod.verify_theorem1_r7(d), "r7 broken run chain")
    count += 1

    # 6. Gap in interval coverage (shrunk nextRuns)
    d = copy.deepcopy(base_r7)
    d["iters"][0]["nextRuns"][0][1] -= 1
    expect_reject(lambda: mod.verify_theorem1_r7(d), "r7 interval coverage gap")
    count += 1

    # 7. Invalid prune on a non-empty box
    d = copy.deepcopy(base_r7)
    d["iters"][0]["kills"][0][4][0] = ["p"]
    expect_reject(lambda: mod.verify_theorem1_r7(d), "r7 invalid prune on non-empty box")
    count += 1

    # 8. Negative primal corner weight in multi-mask leaf
    d = copy.deepcopy(base_r7)
    sm_node = None
    for it in d["iters"]:
        for kill in it["kills"]:
            for bt in kill[4]:
                sm_node = find_first_node(bt, "sm")
                if sm_node is not None:
                    break
            if sm_node is not None:
                break
        if sm_node is not None:
            break
    check(sm_node is not None, "Could not locate sm node in r7 cert")
    sm_node[2][0][0] = -1
    expect_reject(lambda: mod.verify_theorem1_r7(d), "r7 negative multi-mask primal weight")
    count += 1

    # 9. Overloaded bin in multi-mask primal leaf
    d = copy.deepcopy(base_r7)
    sm_node = None
    for it in d["iters"]:
        for kill in it["kills"]:
            for bt in kill[4]:
                sm_node = find_first_node(bt, "sm")
                if sm_node is not None:
                    break
            if sm_node is not None:
                break
        if sm_node is not None:
            break
    sm_node[2][0][0] += d["S"]
    expect_reject(lambda: mod.verify_theorem1_r7(d), "r7 overloaded multi-mask primal bin")
    count += 1

    # 10. Under-covered atom in multi-mask primal leaf
    d = copy.deepcopy(base_r7)
    sm_node = None
    for it in d["iters"]:
        for kill in it["kills"]:
            for bt in kill[4]:
                sm_node = find_first_node(bt, "sm")
                if sm_node is not None:
                    break
            if sm_node is not None:
                break
        if sm_node is not None:
            break
    sm_node[2][0] = [0] * len(sm_node[2][0])
    expect_reject(lambda: mod.verify_theorem1_r7(d), "r7 zeroed multi-mask primal weights")
    count += 1

    # 11. Invalid adaptive 3-bin Hall mask (zero mask on active pair)
    d = copy.deepcopy(base_r7)
    a_node = None
    for it in d["iters"]:
        for kill in it["kills"]:
            for bt in kill[4]:
                a_node = find_first_node(bt, "a")
                if a_node is not None:
                    break
            if a_node is not None:
                break
        if a_node is not None:
            break
    check(a_node is not None, "Could not locate adaptive node in r7 cert")
    rl_node = None
    for rt in a_node[2]:
        rl_node = find_first_rtree_leaf(rt)
        if rl_node is not None:
            break
    check(rl_node is not None, "Could not locate rtree leaf in r7 cert")
    rl_node[1] = [0, 0, 0]
    expect_reject(lambda: mod.verify_theorem1_r7(d), "r7 zero adaptive Hall masks")
    count += 1

    # 12. Unknown tree node kind
    d = copy.deepcopy(base_r7)
    d["iters"][0]["kills"][0][4][0] = ["forged_kind"]
    expect_reject(lambda: mod.verify_theorem1_r7(d), "r7 unknown tree node kind")
    count += 1

    # 13. Tampered final surviving runs (widening final surviving spectrum)
    d = copy.deepcopy(base_r7)
    d["iters"][-1]["nextRuns"][0][1] += 1
    expect_reject(lambda: mod.verify_theorem1_r7(d), "r7 tampered final runs")
    count += 1

    return count


def test_negative_r8(mod, base_r8: dict) -> int:
    count = 0

    # 1. Tampered alpha (A changed so A/S != 21/25)
    d = copy.deepcopy(base_r8)
    d["A"] += 1
    expect_reject(lambda: mod.verify_theorem2_r8(d), "r8 tampered alpha")
    count += 1

    # 2. Non-intersecting 5-bin template
    d = copy.deepcopy(base_r8)
    d["templates"][0] = [1, 2, 4]
    expect_reject(lambda: mod.verify_theorem2_r8(d), "r8 non-intersecting template")
    count += 1

    # 3. Mask out of 5-bin range (>= 32)
    d = copy.deepcopy(base_r8)
    d["templates"][0] = [33, 35, 39]
    expect_reject(lambda: mod.verify_theorem2_r8(d), "r8 out-of-range 5-bin mask")
    count += 1

    # 4. Interval coverage gap
    d = copy.deepcopy(base_r8)
    d["iters"][0]["nextRuns"][0][1] -= 1
    expect_reject(lambda: mod.verify_theorem2_r8(d), "r8 interval coverage gap")
    count += 1

    # 5. Invalid prune on non-empty box
    d = copy.deepcopy(base_r8)
    d["iters"][0]["kills"][0][4][0] = ["p"]
    expect_reject(lambda: mod.verify_theorem2_r8(d), "r8 invalid prune on non-empty box")
    count += 1

    # 6. Negative template index in static leaf
    d = copy.deepcopy(base_r8)
    s_node = find_first_node(d["iters"][0]["kills"][0][4][0], "s")
    check(s_node is not None, "Could not locate s node in r8 cert")
    s_node[1] = -1
    expect_reject(lambda: mod.verify_theorem2_r8(d), "r8 negative template id")
    count += 1

    # 7. Tampered final surviving runs
    d = copy.deepcopy(base_r8)
    d["iters"][-1]["nextRuns"][0][0] -= 1
    expect_reject(lambda: mod.verify_theorem2_r8(d), "r8 tampered final runs")
    count += 1

    return count


def main() -> None:
    mode = "-O" if not __debug__ else "standard"
    mod = load_verifier_module()
    certs = mod.load_certificates()

    test_ast_hygiene()
    test_positive_and_subprocesses(mod, certs)
    n_r7 = test_negative_r7(mod, certs["r7"])
    n_r8 = test_negative_r8(mod, certs["r8"])

    print(
        f"[PASS] Regression suite ({mode} mode): AST hygiene OK, positive checks OK, "
        f"{n_r7 + n_r8}/{n_r7 + n_r8} negative tamper tests rejected "
        f"({n_r7} r=7 + {n_r8} r=8)."
    )


if __name__ == "__main__":
    main()
