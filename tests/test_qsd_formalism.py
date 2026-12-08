# Copyright (c) 2025-2026 Sophontic Inc. (Julian D. Michels).
# Licensed under the BSD 3-Clause License with Explicit Patent Reservation (no patent license granted); see ../LICENSE.

"""Comprehensive verification and adversarial regression suite for Quantitative Symbolic Dynamics (QSD)."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import re

import pytest

from qsd import (
    INVARIANCE_LAW_CLAUSES,
    INVARIANCE_OBLIGATIONS,
    OPERATOR_AXES,
    OPERATOR_LAW_FORMS,
    REGISTRY,
    RELATION_LAW_CLAUSES,
    RELATION_OBLIGATIONS,
    Atom,
    EpochIKernelError,
    PointerActionKernelError,
    Rule,
    SingularMatrixError,
    TransductionAction,
    TransductionError,
    UnderivableScopeError,
    action,
    alphabeta,
    applicable,
    apply_policy,
    argmax_addr,
    borromean_trios,
    branch_disj,
    channel_menu_feasible,
    check_partial_magma_associativity,
    chiral_ring_instability,
    circulation,
    closure,
    clumping_covariance,
    coarsest_lumpable_refinement,
    commutator,
    compare_order_closure,
    compare_values,
    complete_lumpable_projection,
    compose_chain_all_bracketings,
    compose_chain_strict_unique,
    compose_desirability,
    compose_maps,
    compose_relation,
    corridor_desirability_witness,
    couple_pointers,
    decompose_path_current,
    defeasible_support,
    defect_decomposition,
    derive_grid,
    derive_invariance_obligations,
    derive_relation_obligations,
    dot,
    finite_map,
    finite_sat,
    first_moment,
    frobenius_sq,
    gauge_twin_chimera,
    grid_ids,
    group_commutator,
    guarded_or_rescue,
    homophily_energy,
    identity,
    invert_relation,
    load_canonical_sorts,
    lookup,
    loop_resolvent,
    lumpable_partition,
    madd,
    match_atoms,
    matmul,
    meet,
    minimal_deadlock_order,
    minimax,
    moore_penrose_right_section,
    mscale,
    msub,
    multiscale_defect_telescope,
    negate,
    normal_form,
    observation_maximin,
    order_sensitive,
    pooled_versus_labeled,
    population_pair_energy,
    project,
    q,
    rank_one_saddle,
    readout_express,
    resolve,
    run_plan,
    scoped_exists,
    skew_part,
    solve_desirability,
    support_transition,
    sym2_coordinates,
    symmetric_part,
    team_coupling_bellman_defect,
    transduce,
    transpose,
    validate_registry,
    vech,
    verify_registry_necessity_and_impostor_separation,
    zero_sum_matrix_value,
)

RELEASE_ROOT = Path(__file__).resolve().parents[1]


def test_readme_quickstart_snippet() -> None:
    # Execute every fenced ```python ... ``` block in README.md directly so examples never drift
    readme_text = (RELEASE_ROOT / "README.md").read_text(encoding="utf-8")
    py_blocks = re.findall(r"```python\n(.*?)```", readme_text, flags=re.DOTALL)
    assert len(py_blocks) >= 1
    for block in py_blocks:
        ns: dict[str, object] = {}
        exec(compile(block, str(RELEASE_ROOT / "README.md"), "exec"), ns, ns)

    r = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    a = [[Fraction(0), Fraction(1)], [Fraction(-1), Fraction(0)]]
    verdict = couple_pointers(r, a, channel_bound=2)
    assert verdict.rank_feasible is True
    assert verdict.symmetric == ((Fraction(0), Fraction(0)), (Fraction(0), Fraction(0)))

    masks = (0b1011, 0b1100, 0b0110)
    writes = (0b1001, 0b0100, 0b0010)
    protected = (0b1001, 0b0100, 0b0010)
    assert borromean_trios(masks) == ((0, 1, 2),)
    rescue = guarded_or_rescue(masks, writes, protected, universe_bits=4)
    assert rescue.rescued is True
    assert rescue.incompetent_writes == ()
    assert rescue.unprotected_self_writes == ()

    # 2 gen x 2 closure_support x 2 polarity x (2 rank x 3 chiral x 2 skew_chimera x 2 sym_chimera = 24) = 192 cells
    grid = derive_grid(("Cl", "neg", "cpl"), depth_min=0, depth_max=1)
    assert len(grid) == 192
    invariances = derive_invariance_obligations(("Cl", "neg", "cpl"))
    assert {ob.operator for ob in invariances} == {"Cl", "neg", "cpl"}


def test_sorts_schema_doc_one_to_one_sync_and_firewall_hygiene() -> None:
    sorts = load_canonical_sorts()
    ops = sorts["$defs"]["operator"]["enum"]
    value_types = sorts["$defs"]["value_type"]["enum"]
    factors = set(sorts["$defs"]["factor"]["enum"])
    law_forms = set(sorts["$defs"]["law_form"]["enum"])

    assert len(ops) == 21
    assert ops[:14] == [
        "Cl", "neg", "inv", "nf", "pi", "match", "compare",
        "disj", "sat", "addr", "pol", "sup", "exists", "rho",
    ]
    assert ops[14:] == ["cpl", "comm", "transduce", "flux", "quad", "saddle", "cgr"]
    assert set(OPERATOR_AXES) == set(ops)
    assert set(OPERATOR_LAW_FORMS) == set(ops)

    # Every ContrastAxis name is in sorts.json and pairwise distinct across operators (no "support" collision!)
    axis_names = [ax.name for axes in OPERATOR_AXES.values() if axes for ax in axes]
    assert len(axis_names) == len(set(axis_names))
    assert set(axis_names) <= factors
    assert {"polarity", "closure_support", "match_support", "inv_mode", "equivalence_status", "candidate_index"} <= set(axis_names)

    # Cl + match + neg across generations 0..1 preserves BOTH closure_support AND match_support (16 cells, no overwrite)
    cl_neg_grid = derive_grid(("Cl", "neg"), depth_min=0, depth_max=1)
    assert len(cl_neg_grid) == 8
    assert "g0.closure_support_absent.polarity_neg" in grid_ids(cl_neg_grid)

    r0_grid = derive_grid(("Cl", "match", "neg"), depth_min=0, depth_max=1)
    assert len(r0_grid) == 16
    assert "g0.closure_support_absent.match_support_absent.polarity_neg" in grid_ids(r0_grid)
    assert "g1.closure_support_present.match_support_absent.polarity_neg" in grid_ids(r0_grid)

    # Standalone nf and standalone addr derive non-trivial 2-cell contrast grids (closing constant-impostor holes)
    assert len(derive_grid(("nf",), 0, 0)) == 2
    assert len(derive_grid(("addr",), 0, 0)) == 2
    assert len(derive_grid(("Cl", "addr", "pol"), 0, 0)) == 8

    # Relation & invariance 1-to-1 checks
    rels = derive_relation_obligations(("sup", "Cl"))
    assert len(rels) == 1 and rels[0].relation_type == "SupportTransition"
    assert len(INVARIANCE_LAW_CLAUSES) == len(INVARIANCE_OBLIGATIONS)
    assert len(RELATION_LAW_CLAUSES) == len(RELATION_OBLIGATIONS)
    assert {ob.law_form for ob in INVARIANCE_OBLIGATIONS} <= law_forms

    # Exact 1-to-1 carrier alignment between docs/OPERATOR_ALGEBRA.md Section 1 and sorts.json value_type
    algebra_doc = (RELEASE_ROOT / "docs" / "OPERATOR_ALGEBRA.md").read_text(encoding="utf-8")
    sec1 = algebra_doc.split("## 1. Typed Carriers")[1].split("## 2.")[0]
    doc_carriers = re.findall(r"^- `([a-z0-9_]+)`", sec1, flags=re.MULTILINE)
    assert doc_carriers == value_types

    # Validate 54-entry (operator, carrier, facet) registry and LawStatus standing
    validated = validate_registry()
    assert len(validated) == len(REGISTRY) == 54
    assert sum(1 for entry in validated if entry.claim_bearing) == 53
    assert lookup("Cl", carrier="atom", facet="NAF/naive")[0].claim_bearing is False
    assert {entry.operator for entry in validated if entry.claim_bearing} == set(ops)
    assert len(lookup("saddle")) == 5
    assert len(lookup("Cl")) == 10
    assert len(lookup("cgr")) == 4
    assert len(lookup("sat")) == 3
    assert len(lookup("sup")) == 4
    magma_entry = lookup("Cl", carrier="atom", facet="relational/partial_magma_uniqueness")[0]
    assert any(st.law_form == "associativity" and st.support_strength == "falsified" for st in magma_entry.laws)
    oracle_fn, _ = resolve("cpl", "pointer_pair", "chimera/gl_k_gauge_twins_q")
    assert callable(oracle_fn)

    # Firewall check across all tracked source/doc/lean/schema/test files in release
    forbidden_parts = (
        ("Apa", "che"),
        ("target_", "gender"),
        ("cwa_", "binary"),
        ("owa_", "ternary"),
        ("Edit", "Contrast"),
        ("Geometric ", "Reasoning"),
        ("Geometric-", "Reasoning"),
        ("Perturbation-", "Paradigm"),
        ("Corpus", "Realization"),
        ("Cavity", "VM"),
        ("SW", "F1"),
        ("COCO", "NUT"),
        ("Proof", "Writer"),
        ("Rule", "Taker"),
        ("CLU", "TRR"),
        ("Logi", "QA"),
        ("Mini", "Bench"),
    )
    forbidden_patterns = tuple(a + b for a, b in forbidden_parts)
    forbidden_word_re = re.compile(r"\b(?:" + "N_" + "GR" + "|" + "D_" + "GR" + r")\b", flags=re.IGNORECASE)
    for fpath in RELEASE_ROOT.rglob("*"):
        if not fpath.is_file() or fpath.name.startswith("."):
            continue
        if any(
            part.startswith(".") or part in {".lake", ".pytest_cache", "__pycache__"} or part.endswith(".egg-info")
            for part in fpath.relative_to(RELEASE_ROOT).parts
        ):
            continue
        text = fpath.read_text(encoding="utf-8")
        for tok in forbidden_patterns:
            assert tok.lower() not in text.lower(), f"Forbidden token {tok!r} found in {fpath.name}"
        assert forbidden_word_re.search(text) is None, f"Forbidden whole-circuit identifier found in {fpath.name}"

    with pytest.raises(UnderivableScopeError):
        derive_grid(("neg",), depth_min=0, depth_max=1)
    with pytest.raises(UnderivableScopeError):
        derive_grid(("not_an_operator",), 0, 0)


def test_constructive_impostor_separation_across_all_21_operators() -> None:
    report = verify_registry_necessity_and_impostor_separation()
    assert len(report.operators_verified) == 21
    assert report.axis_count == 33
    assert report.invariance_count == 21
    assert report.relation_count == 1
    assert report.total_obligations_verified == 55
    assert report.all_true_kernels_pass is True and report["all_true_kernels_pass"] is True
    assert report.all_impostors_separated is True and report["all_impostors_separated"] is True
    assert report.compositional_xor_requires_product_grid is True
    assert {e.operator for e in report.entries} == set(load_canonical_sorts()["$defs"]["operator"]["enum"])
    assert all(e.passes_when_omitted and e.refuted_when_retained for e in report.entries)
    sym_entry = [e for e in report.entries if e.obligation_id == "axis:chimera_symmetric_shift_regime"]
    assert len(sym_entry) == 1 and sym_entry[0].impostor_name == "skew_only_blind_to_symmetric_sign_reversal"


def test_epoch_i_all_fourteen_operators_and_b9_regressions() -> None:
    f0 = Atom("parent", ("alice", "bob"))
    f1 = Atom("parent", ("bob", "carol"))
    inert = Atom("unrelated", ("dave",))
    rule = Rule((Atom("parent", ("?x", "?y")), Atom("parent", ("?y", "?z"))), Atom("grandparent", ("?x", "?z")))

    c1 = closure([f0, f1], [rule])
    c2 = closure([f1, f0], [rule])
    assert c1 == c2
    assert closure(c1, [rule]) == c1
    assert (Atom("grandparent", ("alice", "carol")) in closure([f0, f1, inert], [rule])) is True

    # Witnessed vs. falsified partial-magma associativity on relational composition
    strict_table = {("gt", "gt"): "gt", ("lt", "lt"): "lt"}
    assert check_partial_magma_associativity(strict_table).is_associative is True
    assert compose_chain_strict_unique(strict_table, ("gt", "gt", "gt")) == "gt"

    non_assoc_table = {("R", "S"): "P", ("P", "T"): "X", ("S", "T"): "Q", ("R", "Q"): "Y"}
    magma_verdict = check_partial_magma_associativity(non_assoc_table)
    assert magma_verdict.is_associative is False
    assert magma_verdict.violating_triples == (("R", "S", "T", "X", "Y"),)
    assert compose_chain_all_bracketings(non_assoc_table, ("R", "S", "T")) == frozenset({"X", "Y"})
    with pytest.raises(EpochIKernelError):
        compose_chain_strict_unique(non_assoc_table, ("R", "S", "T"))

    a = Atom("active", ("cell_1",))
    assert negate(negate(a)) == a
    assert match_atoms(a, Atom("active", ("cell_1",))) is True
    assert match_atoms(a, negate(a)) is False

    unproven = Atom("grandparent", ("carol", "alice"))
    assert apply_policy(c1, unproven, mode="closed_binary") == "False"
    assert apply_policy(c1, unproven, mode="open_ternary") == "Unknown"

    r = {("a", "b"), ("b", "c")}
    s = {("b", "d"), ("c", "e")}
    assert invert_relation(invert_relation(r)) == r
    assert invert_relation(compose_relation(r, s)) == compose_relation(invert_relation(s), invert_relation(r))

    # [B9] normal_form transitive + symmetric equivalence closure across overlapping blocks
    overlapping = [("a", "b"), ("b", "c"), ("d", "e"), ("c", "d")]
    for elem in ("a", "b", "c", "d", "e", "unseen"):
        nf1 = normal_form(overlapping, elem)
        nf2 = normal_form(overlapping, nf1)
        assert nf2 == nf1
    assert normal_form(overlapping, "e") == "a"
    assert normal_form(overlapping, "unseen") == "unseen"

    st = {"coord_0": "val_0", "coord_1": "val_1"}
    base = {"coord_0": "null", "coord_1": "null"}
    assert project(project(st, "coord_1", base), "coord_1", base) == project(st, "coord_1", base)

    assert compare_values(Fraction(7, 3), Fraction(2, 1), "gt") is True
    assert compare_order_closure([("x", "y"), ("y", "z")], "x", "z") == "gt"
    assert branch_disj(
        [{"id": 1, "eliminated": True, "ok": True}, {"id": 2, "eliminated": False, "ok": False}],
        lambda b: bool(b["ok"]),
    ) is False
    assert finite_sat(("u", "v"), (0, 1, 2), lambda m: m["u"] + m["v"] == 2, modality="count") == 3
    assert finite_sat(
        ("u", "v"), (0, 1, 2), lambda m: m["u"] + m["v"] == 2 and m["u"] != m["v"],
        modality="must", query=lambda m: m["u"] in (0, 2),
    ) is True

    # [B9] finite_sat rejects duplicate variable names and duplicate domain elements
    with pytest.raises(EpochIKernelError):
        finite_sat(("u", "u"), (0, 1), lambda m: True, modality="count")
    with pytest.raises(EpochIKernelError):
        finite_sat(("u", "v"), (0, 1, 0), lambda m: True, modality="count")
    with pytest.raises(EpochIKernelError):
        finite_sat(("u",), (0, False), lambda m: True, modality="count")

    assert scoped_exists(["a", "b"], ["c"]) is False
    assert scoped_exists(["a", "b"], ["b", "c"]) is True
    assert argmax_addr({"idx_0": Fraction(1, 3), "idx_1": Fraction(3, 4), "idx_2": Fraction(1, 2)}) == "idx_1"
    assert readout_express("state_alpha", {"state_alpha": "alpha", "state_beta": "beta"}) == "alpha"

    assert defeasible_support(("B", "C"), ("B", "C"), [("B", "C")])["C"] == "undermined"
    assert defeasible_support(("A", "B", "C"), ("A", "B", "C"), [("A", "B"), ("B", "C")])["C"] == "supported"
    b_state, a_state, disp = support_transition(
        ("A", "B", "C"), ("A", "B", "C"), [("B", "C")], [("A", "B"), ("B", "C")], "C"
    )
    assert (b_state, a_state, disp) == ("undermined", "supported", "MOVE")


def test_b1_guarded_or_rescue_all_four_clauses_and_counterexamples() -> None:
    masks = (0b1011, 0b1100, 0b0110)

    # Reviewer counterexample 1: 100% incompetent writes covering bits outside each actor's mask
    incomp_w = (0b0100, 0b0010, 0b1001)
    bad_incomp = guarded_or_rescue(masks, incomp_w, incomp_w, universe_bits=4)
    assert bad_incomp.rescued is False
    assert bad_incomp.covers is False
    assert bad_incomp.incompetent_writes == (0, 1, 2)

    # Reviewer counterexample 2: vacuous zero writes
    bad_zero = guarded_or_rescue(masks, (0, 0, 0), (0, 0, 0), universe_bits=4)
    assert bad_zero.rescued is False
    assert bad_zero.covers is False

    # Unprotected self-writes (writes[0] not subset of protected[0])
    bad_self = guarded_or_rescue(masks, (0b1001, 0b0100, 0b0010), (0b1000, 0b0100, 0b0010), universe_bits=4)
    assert bad_self.rescued is False
    assert bad_self.unprotected_self_writes == (0,)

    # Cross-actor leak (actor 1 also writes bit 3 owned by actor 0)
    bad_leak = guarded_or_rescue(masks, (0b1001, 0b1100, 0b0010), (0b1001, 0b0100, 0b0010), universe_bits=4)
    assert bad_leak.rescued is False
    assert (1, 0) in bad_leak.leaks

    # Input validation: bool universe_bits, negative/bool/oversize bitmasks
    for bad_ub in (0, -1, True):
        with pytest.raises(PointerActionKernelError):
            guarded_or_rescue((1,), (1,), (1,), universe_bits=bad_ub)  # type: ignore[arg-type]
    with pytest.raises(PointerActionKernelError):
        guarded_or_rescue((0b10000,), (0,), (0,), universe_bits=4)
    with pytest.raises(PointerActionKernelError):
        guarded_or_rescue((True,), (1,), (1,), universe_bits=1)  # type: ignore[list-item]
    with pytest.raises(PointerActionKernelError):
        meet(())
    assert minimal_deadlock_order(masks) == 3


def test_b2_flux_zero_edge_invariance_dag_transport_and_simple_circulation() -> None:
    # Adding zero-count edge ("w", "u"): 0 NEVER changes edges, Hodge parts, or regime
    open_path = decompose_path_current(("u", "v", "w"), {("u", "v"): 1, ("v", "w"): 1}, progress=0)
    padded_zero = decompose_path_current(("u", "v", "w"), {("u", "v"): 1, ("v", "w"): 1, ("w", "u"): 0}, progress=0)
    assert open_path == padded_zero
    assert open_path.regime == "unproductive_transport"

    # DAG net current u -> v -> w with reciprocal chord u <-> w (J_uw == 0) is unproductive_transport, NOT cyclic_livelock
    dag_with_chord = decompose_path_current(
        ("u", "v", "w"),
        {("u", "v"): 1, ("v", "w"): 1, ("u", "w"): 1, ("w", "u"): 1},
        progress=0,
    )
    assert dag_with_chord.regime == "unproductive_transport"
    # Orthogonal Kirchhoff-Hodge split still holds: <gradient, cycle> == 0
    g_vec = [dag_with_chord.gradient_part[e] for e in dag_with_chord.edges]
    c_vec = [dag_with_chord.cycle_part[e] for e in dag_with_chord.edges]
    assert dot(g_vec, c_vec) == Fraction(0)

    # Genuine directed cycle in J^+ is cyclic_livelock
    livelock = decompose_path_current(("u", "v", "w"), {("u", "v"): 2, ("v", "w"): 2, ("w", "u"): 2}, progress=0)
    assert livelock.regime == "cyclic_livelock"
    assert circulation(livelock, ("u", "v", "w")) == Fraction(6)

    # Non-simple or <3-vertex cycles rejected in circulation
    with pytest.raises(PointerActionKernelError):
        circulation(livelock, ("u", "v"))
    with pytest.raises(PointerActionKernelError):
        circulation(livelock, ("u", "v", "u", "w"))


def test_b3_b4_b5_exact_coercion_transduce_and_couple_pointers() -> None:
    # [B3] run_plan validates non-negative cone even on empty plan, and applicable/TransductionAction reject floats/bools
    with pytest.raises(PointerActionKernelError):
        run_plan({"seed"}, (-1,), ())
    assert len(run_plan({"seed"}, (0,), ())) == 1
    act = action("step", pre={"seed"}, delete={"seed"}, add={"done"}, cost=(2,), gain=(5,))
    with pytest.raises(PointerActionKernelError):
        applicable({"seed"}, (2.0,), act)
    with pytest.raises(PointerActionKernelError):
        applicable("seed", (2,), act)  # bare string refused
    with pytest.raises(PointerActionKernelError):
        TransductionAction("bad", frozenset({"a"}), frozenset(), frozenset(), (1.5,), (0,))  # type: ignore[arg-type]
    with pytest.raises(TransductionError):
        transduce({"seed"}, (1,), act)

    # [B4] couple_pointers allows c > channel_bound, m=1 gives relative_rank == 0, collinear rank_one_saddle returns det=0
    collinear_c2 = couple_pointers(((1, 2), (2, 4)), ((1, 0), (2, 0)), channel_bound=1)
    assert collinear_c2.rank == 1 and collinear_c2.rank_feasible is True
    full_c2 = couple_pointers(((1, 0), (0, 1)), ((1, 0), (0, 1)), channel_bound=1)
    assert full_c2.rank == 2 and full_c2.rank_feasible is False
    m1_verdict = couple_pointers(((3, -1),), ((2, 5),), channel_bound=2)
    assert m1_verdict.relative_rank == 0

    col_saddle = rank_one_saddle((2, 4, -6), (-1, -2, 3))
    assert col_saddle.gram == 0 and col_saddle.det_symmetric_on_span == 0
    assert col_saddle.closed_form == 0 and col_saddle.is_saddle is False
    with pytest.raises(PointerActionKernelError):
        channel_menu_feasible(((1, 0), (0, 1)), channel_bound=0)
    with pytest.raises(PointerActionKernelError):
        channel_menu_feasible(((1, 0), (0, 1)), channel_bound=True)

    # Gauge twin quantifier distinction: involutive G == G^-1 != I has chimera_skew == 0 yet chimera_moves is True
    inv_twin = gauge_twin_chimera((1, 1), (1, 1), ((1, 0), (0, -1)))
    assert inv_twin.monoculture_hold is True
    assert inv_twin.chimera_skew == Fraction(0)
    assert inv_twin.chimera_moves is True

    # [B5] Float, bool, non-square, and ragged input rejection across all public linear-algebra helpers
    for bad_mat in (((0.5,),), ((True,),), ((1, 2), (3,))):
        with pytest.raises(PointerActionKernelError):
            transpose(bad_mat)  # type: ignore[arg-type]
        with pytest.raises(PointerActionKernelError):
            frobenius_sq(bad_mat)  # type: ignore[arg-type]
        with pytest.raises(PointerActionKernelError):
            mscale(2, bad_mat)  # type: ignore[arg-type]
    with pytest.raises(PointerActionKernelError):
        matmul(((1.0,),), ((1,),))  # type: ignore[arg-type]
    with pytest.raises(PointerActionKernelError):
        madd(((True,),), ((1,),))  # type: ignore[arg-type]
    with pytest.raises(PointerActionKernelError):
        msub(((1,),), ((0.1,),))  # type: ignore[arg-type]
    with pytest.raises(PointerActionKernelError):
        dot((1, 0.5), (1, 2))
    with pytest.raises(PointerActionKernelError):
        symmetric_part(((1, 2, 3), (4, 5, 6)))
    with pytest.raises(PointerActionKernelError):
        skew_part(((1, 2, 3), (4, 5, 6)))
    with pytest.raises(PointerActionKernelError):
        first_moment(((1, 2), (3, 4, 5)))
    with pytest.raises(PointerActionKernelError):
        identity(True)


def test_b6_b7_b8_desirability_comm_sym2_mixed_obs_and_krylov_cgr() -> None:
    # [B6] compose_desirability handles complementary tasks with single-task zero reachable desirability
    # Disconnected 2-state interior: state 0 reaches boundary 0; state 1 reaches boundary 1
    p_ii_disc = ((Fraction(1, 2), 0), (0, Fraction(1, 2)))
    p_ib_disc = ((Fraction(1, 2), 0), (0, Fraction(1, 2)))
    comp_disc = compose_desirability(
        p_ii_disc, p_ib_disc, Fraction(4, 5), weights=(1, 2), boundary_tasks=((1, 0), (0, 1))
    )
    assert comp_disc.bellman_residual == (Fraction(0), Fraction(0))
    assert comp_disc.component_verdicts[0].policy_ii[1] == (Fraction(0), Fraction(0))
    assert comp_disc.optimal_policy_ii == ((Fraction(2, 5), Fraction(0)), (Fraction(0), Fraction(2, 5)))
    assert comp_disc.optimal_policy_ib == ((Fraction(3, 5), Fraction(0)), (Fraction(0), Fraction(3, 5)))

    # Spectral solvability: gamma == 1 works on absorbing corridor, trapped recurrent state fails
    abs_one = solve_desirability(((Fraction(1, 2),),), ((Fraction(1, 2),),), gamma_i=1, z_b=(1,))
    assert abs_one.desirability_i == (Fraction(1),)
    with pytest.raises(SingularMatrixError):
        solve_desirability(((1,),), ((0,),), gamma_i=1, z_b=(1,))

    # [B7] pooled_versus_labeled checks actor-matched [A^c, B^c] and enforces matching actor counts
    e01 = ((0, 1), (0, 0))
    e10 = ((0, 0), (1, 0))
    z2 = ((0, 0), (0, 0))
    cross_only = pooled_versus_labeled([e01, z2], [z2, e10])
    assert cross_only.labeled_nonzero is False
    matched_nonzero = pooled_versus_labeled([e01, mscale(-1, e01)], [e10, mscale(-1, e10)])
    assert matched_nonzero.labeled_nonzero is True and matched_nonzero.pooled_zero is True
    with pytest.raises(PointerActionKernelError):
        pooled_versus_labeled([e01], [e10, z2])

    # [B8] sym2_coordinates off-diagonal weight 2 & <vech(H), sym2(D)> == D^T H D + H symmetry + index bounds
    h_sym = ((2, -3), (-3, 5))
    hv = homophily_energy((4, 1), (1, 3), h_sym)
    assert hv.sym2 == (Fraction(9), Fraction(-12), Fraction(4))
    assert dot(vech(h_sym), hv.sym2) == hv.energy
    with pytest.raises(PointerActionKernelError):
        homophily_energy((1, 0), (0, 1), ((1, 2), (0, 1)))
    with pytest.raises(PointerActionKernelError):
        population_pair_energy(((0, 0), (1, 1)), h_sym, pairs=[(-1, 0)])

    # [B8] Pure vs behavioral-mixed observation_maximin on Matching Pennies
    mp_pay = {("s0", "a0"): 1, ("s0", "a1"): 0, ("s1", "a0"): 0, ("s1", "a1"): 1}
    assert observation_maximin(("s0", "s1"), ("a0", "a1"), mp_pay, {"s0": "same", "s1": "same"}, mixed=False) == Fraction(0)
    assert observation_maximin(("s0", "s1"), ("a0", "a1"), mp_pay, {"s0": "same", "s1": "same"}, mixed=True) == Fraction(1, 2)
    assert observation_maximin(("s0", "s1"), ("a0", "a1"), mp_pay, {"s0": "s0", "s1": "s1"}, mixed=True) == Fraction(1)

    # [B8] Negative index rejection on lumpable_partition / coarsest_lumpable_refinement + Krylov completion & Pythagorean split
    with pytest.raises(PointerActionKernelError):
        lumpable_partition((-1, 0), ("A", "B"))
    with pytest.raises(PointerActionKernelError):
        coarsest_lumpable_refinement((0, -1), ("A", "B"))

    pi_non_orth = ((1, 1, 0, 0), (0, 0, 1, 1))
    lam_mp = moore_penrose_right_section(pi_non_orth)
    phi_leaky = (
        (Fraction(4, 5), Fraction(1, 10), Fraction(1, 5), 0),
        (Fraction(1, 10), Fraction(3, 5), 0, Fraction(1, 5)),
        (Fraction(-1, 5), 0, Fraction(3, 5), Fraction(1, 10)),
        (0, Fraction(-1, 5), Fraction(1, 10), Fraction(2, 5)),
    )
    dec_mp = defect_decomposition(pi_non_orth, lam_mp, phi_leaky, ((Fraction(1, 2), 0), (0, Fraction(1, 3))))
    assert dec_mp.orthogonal_section is True and dec_mp.pythagorean_holds is True and dec_mp.lumpable is False

    krylov = complete_lumpable_projection(pi_non_orth, phi_leaky)
    assert krylov.added_rows >= 1
    assert krylov.decomposition.lumpable is True
    assert frobenius_sq(krylov.decomposition.defect) == Fraction(0)


def test_remaining_epoch_ii_operators_end_to_end() -> None:
    with pytest.raises(PointerActionKernelError):
        q(0.5)

    below = chiral_ring_instability(decay_a=1, coupling_k=Fraction(3, 2), cubic_b=1)
    above = chiral_ring_instability(decay_a=1, coupling_k=3, cubic_b=1)
    sym_ring = chiral_ring_instability(decay_a=1, coupling_k=3, symmetric_coupling=True)
    assert below.hopf_unstable is False and below.oscillatory is True
    assert above.hopf_unstable is True and above.limit_cycle_radius_sq == Fraction(1, 2)
    assert sym_ring.oscillatory is False and sym_ring.hopf_unstable is False

    rot = ((0, -1), (1, 0))
    shr = ((1, 1), (0, 1))
    assert commutator(rot, shr) != ((0, 0), (0, 0))
    assert group_commutator(rot, shr) != ((1, 0), (0, 1))
    assert loop_resolvent(((Fraction(1, 2), 0), (0, Fraction(1, 3)))) == ((Fraction(2), Fraction(0)), (Fraction(0), Fraction(3, 2)))
    assert order_sensitive(finite_map((1, 2, 0)), finite_map((1, 0, 2))) is True

    tree = ("max", (("L", ("min", (("l", 3), ("r", 5)))), ("R", ("min", (("l", 2), ("r", 9))))))
    v_mm = minimax(tree)
    v_ab, leaves = alphabeta(tree)
    assert v_mm == v_ab == Fraction(3) and leaves < 4
    assert zero_sum_matrix_value(((1, -1), (-1, 1))).value == Fraction(0)

    des_comp, right_probs = corridor_desirability_witness(length=7, gamma=Fraction(4, 5), weights=(1, 1))
    assert right_probs == (Fraction(4, 17), Fraction(8, 25), Fraction(1, 2), Fraction(17, 25), Fraction(13, 17))
    p_ii_pert = (
        (0, Fraction(3, 4), 0, 0, 0),
        (Fraction(1, 2), 0, Fraction(1, 2), 0, 0),
        (0, Fraction(1, 2), 0, Fraction(1, 2), 0),
        (0, 0, Fraction(1, 2), 0, Fraction(1, 2)),
        (0, 0, 0, Fraction(1, 2), 0),
    )
    p_ib_pert = ((Fraction(1, 4), 0), (0, 0), (0, 0), (0, 0), (0, Fraction(1, 2)))
    assert team_coupling_bellman_defect(
        p_ii_pert, p_ib_pert, Fraction(4, 5), des_comp.composed_z_i, des_comp.composed_z_b
    ).superposition_broken is True

    pi1 = ((Fraction(1, 2), Fraction(1, 2), 0), (0, 0, 1))
    lam1 = ((1, 0), (1, 0), (0, 1))
    phi0 = ((Fraction(1, 2), Fraction(1, 4), 0), (Fraction(1, 4), Fraction(1, 2), 0), (0, 0, 1))
    phi1 = ((Fraction(3, 4), 0), (0, 1))
    pi2 = ((Fraction(1, 2), Fraction(1, 2)),)
    phi2 = ((Fraction(7, 8),),)
    tele = multiscale_defect_telescope([pi1, pi2], [phi0, phi1, phi2], sections=[lam1, ((1,), (1,))])
    assert len(tele.stage_defects) == 2
    assert lumpable_partition(finite_map((1, 0, 2, 2)), ("A", "A", "B", "B")) is True
    assert coarsest_lumpable_refinement(finite_map((1, 2, 2)), ("A", "A", "B")) == (0, 1, 2)
    clump = clumping_covariance(((1, 0), (3, 2)), ((2, 0), (0, 1)))
    assert clump.mean_of_quadratic - clump.quadratic_of_mean == clump.trace_m_sigma == Fraction(3)


def test_stratified_naf_grounded_trace_restoration_and_w1_w2_overlap() -> None:
    from itertools import permutations
    from qsd import (
        AttackEdit,
        ContradictionError,
        DELETE_ATTACK,
        INSERT_ATTACK,
        NonStratifiableError,
        claim_decision_rank,
        claim_preserving_edit_signature,
        closure_naive_naf,
        closure_stratified,
        closure_with_provenance_stratified,
        defeat_depth,
        grounded_labelling,
        grounded_trace,
        minimal_support_dag,
        query_stratified,
        restoration_certificate,
        settling_rank,
        stratify_ground,
        stratify_predicates,
        verify_w1_w2_overlap,
    )

    # 1. Stratified NAF is rule-order-independent whereas naive NAF is rule-order-dependent
    facts = [Atom("bird", ("tweety",)), Atom("penguin", ("tweety",))]
    r_def = Rule((Atom("bird", ("?x",)), Atom("ab", ("?x",), negated=True)), Atom("flies", ("?x",)))
    r_exc = Rule((Atom("penguin", ("?x",)),), Atom("ab", ("?x",)))
    naive_def_first = closure_naive_naf(facts, [r_def, r_exc])
    naive_exc_first = closure_naive_naf(facts, [r_exc, r_def])
    assert Atom("flies", ("tweety",)) in naive_def_first
    assert Atom("flies", ("tweety",)) not in naive_exc_first
    for perm in permutations([r_def, r_exc]):
        assert closure_stratified(facts, perm) == frozenset({
            Atom("bird", ("tweety",)), Atom("penguin", ("tweety",)), Atom("ab", ("tweety",)),
        })
        assert query_stratified(facts, perm, Atom("flies", ("tweety",)), mode="open_ternary") == "Unknown"
        assert query_stratified(facts, perm, Atom("flies", ("tweety",)), mode="closed_binary") == "False"

    # 2. Local stratification (stratify_ground) refines coarse predicate stratification on 2-arg verbs
    two_arg_rule = Rule((Atom("needs", ("?x", "alpha")), Atom("needs", ("?x", "beta"), negated=True)), Atom("ready", ("?x",)))
    two_arg_cycle = Rule((Atom("needs", ("?x", "alpha")),), Atom("needs", ("?x", "beta"), negated=True))
    with pytest.raises(NonStratifiableError):
        stratify_predicates([two_arg_rule, Rule((Atom("needs", ("?x", "beta"), negated=True),), Atom("needs", ("?x", "alpha")))])
    buckets = stratify_ground([two_arg_cycle, two_arg_rule], ("u1",))
    assert len(buckets) >= 1

    # 3. Ground negative cycle -> NonStratifiableError; derived contradiction -> ContradictionError
    neg_cyc = [
        Rule((Atom("p", ("a",), negated=True),), Atom("q", ("a",))),
        Rule((Atom("q", ("a",), negated=True),), Atom("p", ("a",))),
    ]
    with pytest.raises(NonStratifiableError):
        closure_stratified([], neg_cyc, ("a",))

    contradict_rules = [
        Rule((Atom("seed", ("a",)),), Atom("p", ("a",))),
        Rule((Atom("seed", ("a",)),), Atom("p", ("a",), negated=True)),
    ]
    with pytest.raises(ContradictionError):
        query_stratified([Atom("seed", ("a",))], contradict_rules, Atom("p", ("a",)))

    # 4. Stratified provenance & minimal support DAG
    closed_prov, prov = closure_with_provenance_stratified(facts, [r_def, r_exc])
    assert Atom("ab", ("tweety",)) in closed_prov
    dag = minimal_support_dag(facts, prov, Atom("ab", ("tweety",)))
    assert dag == (Atom("penguin", ("tweety",)), Atom("ab", ("tweety",)))

    # 5. Grounded stage trace, AttackEdit restoration, and isomorphism-invariant signature
    stages = grounded_trace(("a", "b", "claim"), (("a", "b"), ("b", "claim")))
    assert len(stages) == 3
    assert stages[0].in_arguments == ()
    assert stages[1].in_arguments == ("a",)
    assert stages[2].in_arguments == ("a", "claim")
    assert settling_rank(("a", "b", "claim"), (("a", "b"), ("b", "claim"))) == 2
    assert claim_decision_rank(("a", "b", "claim"), (("a", "b"), ("b", "claim")), "claim") == 2
    lab = grounded_labelling(("a", "b", "claim"), (("a", "b"), ("b", "claim")))
    assert defeat_depth(lab, (("a", "b"), ("b", "claim")), "claim") == 2

    edit = AttackEdit(DELETE_ATTACK, "a", "b")
    assert edit.inverse() == AttackEdit(INSERT_ATTACK, "a", "b")
    cert = restoration_certificate(("a", "b", "claim"), (("a", "b"), ("b", "claim")), "claim", edit)
    assert cert["restored"] is True and cert["forward"]["relation"] == "MOVE"

    sig_1 = claim_preserving_edit_signature(("a", "b", "claim"), (("a", "b"), ("b", "claim")), "claim", edit)
    sig_2 = claim_preserving_edit_signature(
        ("x9", "y2", "claim"), (("x9", "y2"), ("y2", "claim")), "claim", AttackEdit(DELETE_ATTACK, "x9", "y2")
    )
    assert sig_1 == sig_2

    # 6. W1 == W2 Stratified Defeat Overlap Theorem + W2-only cycles (including externally defeated cycle -> supported)
    overlap_cases = (
        (("claim",), (), "supported"),
        (("claim", "a"), (("a", "claim"),), "undermined"),
        (("claim", "a", "b"), (("a", "claim"), ("b", "a")), "supported"),
        (("claim", "a", "b", "c"), (("a", "claim"), ("b", "a"), ("c", "b")), "undermined"),
        (("claim", "a", "b", "c"), (("a", "claim"), ("b", "claim"), ("c", "a")), "undermined"),
        (("claim", "a", "b", "c", "d"), (("a", "claim"), ("b", "claim"), ("c", "a"), ("d", "b")), "supported"),
    )
    for args, attacks, expected in overlap_cases:
        v = verify_w1_w2_overlap(args, attacks, "claim")
        assert v.w1_stratifiable is True
        assert v.w1_support_state == v.w2_support_state == expected
        assert v.overlap_agrees is True

    mutual_cyc = verify_w1_w2_overlap(("claim", "a"), (("a", "claim"), ("claim", "a")), "claim")
    assert mutual_cyc.w1_stratifiable is False and mutual_cyc.w2_support_state == "undecided"
    ext_def_cyc = verify_w1_w2_overlap(("claim", "a", "c"), (("a", "claim"), ("claim", "a"), ("c", "a")), "claim")
    assert ext_def_cyc.w1_stratifiable is False and ext_def_cyc.w2_support_state == "supported"


def test_relational_graph_closure_4state_ordering_and_dual_sat_facets() -> None:
    from qsd import (
        CANONICAL_RELATIONAL_SYSTEM,
        ConstraintKernelError,
        InconsistentOrderError,
        QuantityKernelError,
        close_relation_graph,
        compare_named_quantity,
        compare_order_boolean,
        feasible_assignment_cardinality_bucket,
        invert_order,
        qualitative_operand_state,
        schedule_feasible_assignments,
        schedule_satisfies,
         scoped_witnesses,
        selected_option_live,
        selection_feasible_models,
        selection_satisfies,
        total_inverse,
        transitive_order_closure,
        validate_relation_graph,
    )

    # 1. 10-element CANONICAL_RELATIONAL_SYSTEM: 1/15 non-associativity & partiality asymmetry
    verdict = check_partial_magma_associativity(CANONICAL_RELATIONAL_SYSTEM.flat_composition_table)
    assert verdict.is_associative is False
    assert verdict.defined_triples == 15
    assert verdict.violating_triples == (("partner", "child", "inv-grand", "inv-child", "inv-affinal"),)
    for meta in CANONICAL_RELATIONAL_SYSTEM.meta_to_surface:
        inv_m = total_inverse(meta)
        assert inv_m is not None and total_inverse(inv_m) == meta

    # Ambiguous (partner, child, inv-grand) chain fails is_strictly_unique; unambiguous (child, child) passes
    ambig = validate_relation_graph(
        [("0", "1"), ("1", "2"), ("2", "3")],
        ["partner_a", "child_a", "inv_grand_a"],
        ("0", "3"),
        "inv_child_a",
        "reg_a",
    )
    assert ambig.ok is True and ambig.is_unique is False and ambig.is_strictly_unique() is False

    clean_rel = validate_relation_graph(
        [("0", "1"), ("1", "2")],
        ["child_a", "child_b"],
        ("0", "2"),
        "grand_b",
        "reg_b",
    )
    assert clean_rel.is_strictly_unique("grand_b") is True

    # Partiality asymmetry: child o inv-grand = inv-child, reverse grand o inv-child undefined, completed by total_inverse
    closed_asym = close_relation_graph([("0", "1"), ("1", "2")], ["child", "inv-grand"])
    assert closed_asym[("0", "2")] == frozenset({"inv-child"})
    assert closed_asym[("2", "0")] == frozenset({"child"})

    # 2. Strict ordering closure anti-automorphism & 4-state qualitative morphism
    pairs = [("a", "b"), ("b", "c")]
    assert invert_order(transitive_order_closure(pairs)) == transitive_order_closure(invert_order(pairs))
    with pytest.raises(InconsistentOrderError):
        transitive_order_closure([("a", "b"), ("b", "a")])

    assert qualitative_operand_state(pairs, "a", "a") == "eq"
    assert qualitative_operand_state(pairs, "a", "d") == "distinct_incomparable"
    assert compare_order_boolean(pairs, "a", "ge", "a") is True
    assert compare_order_boolean(pairs, "a", "gt", "a") is False
    assert compare_order_boolean(pairs, "a", "ge", "d") is False

    assert compare_named_quantity({"m1": Fraction(5, 2), "m2": 2}, "m1", "gt", right="m2") is True
    assert compare_named_quantity({"m1": Fraction(5, 2)}, "m1", "le", threshold=3) is True
    with pytest.raises(QuantityKernelError):
        compare_named_quantity({"m1": 1}, "m1", "gt", right="m1", threshold=0)

    # 3. Dual-space finite sat (schedule + selection) + live options + scoped witnesses
    sched_constraints = [
        {"kind": "before", "left": "A", "right": "B"},
        {"kind": "not_adjacent", "left": "A", "right": "B"},
        {"kind": "not_slot", "item": "C", "slot": "s1"},
    ]
    sched_models = schedule_feasible_assignments(("A", "B", "C"), ("s1", "s2", "s3"), sched_constraints)
    assert len(sched_models) == 1 and sched_models[0] == {"A": "s1", "C": "s2", "B": "s3"}
    assert schedule_satisfies(("A", "B", "C"), ("s1", "s2", "s3"), sched_constraints, {"kind": "must_assign", "item": "C", "slot": "s2"}) is True
    assert feasible_assignment_cardinality_bucket(len(sched_models)) == "one"

    sel_constraints = [
        {"kind": "exact_size", "value": 2},
        {"kind": "include", "item": "x1"},
        {"kind": "not_adjacent_selected", "left": "x1", "right": "x2"},
    ]
    sel_models = selection_feasible_models(("x1", "x2", "x3", "x4"), sel_constraints)
    assert sel_models == (("x1", "x3"), ("x1", "x4"))
    assert selection_satisfies(("x1", "x2", "x3", "x4"), sel_constraints, {"kind": "may_include", "item": "x3"}) is True
    assert selection_satisfies(("x1", "x2", "x3", "x4"), sel_constraints, {"kind": "must_include", "item": "x1"}) is True
    with pytest.raises(ConstraintKernelError):
        selection_feasible_models(("x1", "x1"), ())

    assert selected_option_live(("opt_a", "opt_b", "opt_c"), "opt_b", ("opt_a",)) is True
    assert selected_option_live(("opt_a", "opt_b"), "opt_a", ("opt_a",)) is False
    assert scoped_witnesses(("u1", "u2"), ("u2", "u3"), universe=("u1", "u2", "u3")) == frozenset({"u2"})


def test_weave_algebra_all_seven_spec_obligations() -> None:
    from itertools import permutations
    from qsd import (
        Component,
        InstantiationRule,
        Port,
        Weave,
        WeaveComponentError,
        WeaveCycleError,
        WeaveNonStratifiableError,
        WeavePortError,
        WeaveValidationError,
        audit_p4,
        evaluate_dataflow,
        evaluate_fixed_point,
        evaluate_stratified,
        weave_closure,
    )

    # Obligation 1 & 2: All-permutation order-independence & dataflow == fixed_point on acyclic multi-family weave
    c_rel = Component("rel", "relational", {"edges": [("u0", "u1"), ("u1", "u2")], "edge_labels": ["child", "child"]})
    c_ord = Component("ord", "ordering", {"dimension": "rank", "pairs": [("u0", "u1"), ("u1", "u2")]})
    c_horn = Component(
        "horn",
        "horn",
        {
            "facts": [],
            "rules": [
                Rule((Atom("grand", ("?x", "u2")), Atom("gt_rank", ("?x", "u2"))), Atom("senior_lineage", ("?x",))),
            ],
        },
    )
    ports = (Port("rel", "horn", "relational"), Port("ord", "horn", "ordering"))
    base_weave = Weave(components=(c_rel, c_ord, c_horn), ports=ports)
    fp_ref = evaluate_fixed_point(base_weave)
    df_ref = evaluate_dataflow(base_weave)
    assert fp_ref == df_ref
    assert Atom("senior_lineage", ("u0",)) in fp_ref["horn"]

    for perm in permutations((c_rel, c_ord, c_horn)):
        assert evaluate_fixed_point(Weave(components=tuple(perm), ports=ports)) == fp_ref

    # Cyclic monotone weave works under evaluate_fixed_point, rejects under evaluate_dataflow
    cyc_weave = Weave(
        components=(
            Component("h1", "horn", {"facts": [Atom("p", ("a",))], "rules": [Rule((Atom("q", ("?x",)),), Atom("r", ("?x",)))]}),
            Component("h2", "horn", {"facts": [], "rules": [Rule((Atom("p", ("?x",)),), Atom("q", ("?x",)))]}),
        ),
        ports=(Port("h1", "h2", "horn"), Port("h2", "h1", "horn")),
    )
    with pytest.raises(WeaveCycleError):
        evaluate_dataflow(cyc_weave)
    cyc_fp = evaluate_fixed_point(cyc_weave)
    assert Atom("r", ("a",)) in cyc_fp["h1"]

    # Obligation 3 & 6: Cross-kernel Tweety (horn -> iota -> grounded), W1==W2 woven overlap, & negative cycle kill
    h_prod = Component(
        "producer",
        "horn",
        {
            "facts": [Atom("bird", ("tweety",)), Atom("penguin", ("tweety",))],
            "rules": [Rule((Atom("penguin", ("?x",)),), Atom("is_penguin", ("?x",)))],
        },
    )
    g_cons = Component(
        "consumer_w2",
        "grounded",
        {
            "arguments": ["fly", "no_fly"],
            "attacks": [],
            "iota": [InstantiationRule(Atom("is_penguin", ("tweety",)), "no_fly", ("fly",))],
            "export": {"fly": "w2_flies", "no_fly": "w2_grounded"},
        },
    )
    w_tweety = Weave(components=(g_cons, h_prod), ports=(Port("producer", "consumer_w2", "horn"),))
    res_w2 = weave_closure(w_tweety)
    assert Atom("w2_flies", ("fly",)) not in res_w2["consumer_w2"]
    assert Atom("w2_grounded", ("no_fly",)) in res_w2["consumer_w2"]

    # Same defeat realized via NAF/stratified horn component (W1 == W2 on woven overlap)
    h_w1 = Component(
        "consumer_w1",
        "horn",
        {
            "facet": "NAF/stratified",
            "facts": [Atom("arg_fly", ("tweety",))],
            "rules": [
                Rule((Atom("arg_fly", ("?x",)), Atom("is_penguin", ("?x",), negated=True)), Atom("w1_flies", ("?x",))),
            ],
        },
    )
    res_w1 = weave_closure(Weave(components=(h_w1, h_prod), ports=(Port("producer", "consumer_w1", "horn"),)))
    assert (Atom("w1_flies", ("tweety",)) in res_w1["consumer_w1"]) == (Atom("w2_flies", ("fly",)) in res_w2["consumer_w2"])

    # Reversed cross-kernel negative cycle -> WeaveNonStratifiableError
    h_neg_back = Component(
        "neg_back",
        "horn",
        {
            "facet": "NAF/stratified",
            "facts": [Atom("seed", ("tweety",))],
            "rules": [Rule((Atom("seed", ("?x",)), Atom("w2_flies", ("fly",), negated=True)), Atom("is_penguin", ("?x",)))],
        },
    )
    neg_cyc_weave = Weave(
        components=(h_neg_back, g_cons),
        ports=(Port("neg_back", "consumer_w2", "horn"), Port("consumer_w2", "neg_back", "grounded")),
    )
    with pytest.raises(WeaveNonStratifiableError):
        evaluate_stratified(neg_cyc_weave)

    # Obligation 4: P2 port-grain meta-set uniqueness rejects ambiguous relational export
    bad_rel = Component(
        "bad_rel",
        "relational",
        {"edges": [("0", "1"), ("1", "2"), ("2", "3")], "edge_labels": ["partner", "child", "inv-grand"]},
    )
    sink = Component("sink", "horn", {"facts": [], "rules": [Rule((Atom("inv-child", ("?x", "3")),), Atom("hit", ("?x",)))]})
    with pytest.raises(WeavePortError):
        weave_closure(Weave(components=(bad_rel, sink), ports=(Port("bad_rel", "sink", "relational"),)))

    # Obligation 5: P1, NAF/naive ban, >1 free var ban, P3 component error, P4-static & P4-dynamic
    with pytest.raises(WeaveValidationError):
        weave_closure(Weave(components=(c_ord, c_horn), ports=(Port("ord", "horn", "horn"),)))
    with pytest.raises(WeaveValidationError):
        weave_closure(Weave(components=(Component("bad_naf", "horn", {"facet": "NAF/naive"}),)))
    with pytest.raises(WeaveValidationError):
        weave_closure(Weave(components=(Component("multivar", "horn", {"rules": [Rule((Atom("r", ("?x", "?y")),), Atom("s", ("?x",)))]}),)))
    with pytest.raises(WeaveValidationError):
        weave_closure(Weave(
            components=(
                Component("a", "horn", {"facts": [Atom("shared", ("x",))]}),
                Component("b", "horn", {"facts": [Atom("shared", ("y",))]}),
            )
        ))
    with pytest.raises(WeaveComponentError):
        weave_closure(Weave(components=(Component("cyc_ord", "ordering", {"dimension": "d", "pairs": [("a", "b"), ("b", "a")]}),)))

    # P4-dynamic catches an undeclared injected atom altering a target's own-vocabulary closure
    clean_a = Component("a", "horn", {"facts": [Atom("src", ("e1",))]})
    clean_b = Component("b", "horn", {"facts": [], "rules": [Rule((Atom("trigger", ("?x",)),), Atom("derived_b", ("?x",)))]})
    w_p4 = Weave(components=(clean_a, clean_b), ports=())
    tampered_views = {"a": {Atom("src", ("e1",))}, "b": {Atom("trigger", ("e1",)), Atom("derived_b", ("e1",))}}
    with pytest.raises(WeavePortError):
        audit_p4(w_p4, tampered_views)


def test_extension_calculus_transduction_intake_and_pedagogy() -> None:
    from qsd import (
        DependencyPoset,
        DevelopmentalRound,
        EffortDeclaration,
        ExtensionCalculusError,
        OperationalStructure,
        RealizationPresheaf,
        StratumIntakeInput,
        TargetCertificate,
        TransductionRoutingError,
        classify_intake_stratum,
        classify_variation,
        conflict_falsifier_witness,
        derive_operator_lattice,
        detect_policy_conflict,
        evaluate_round_status,
        inert_load_routing_witness,
        make_realization,
        sibling_transport_falsifier_witness,
        verify_coordinate_invariance,
        verify_intake_completeness,
        verify_lattice_antichains,
        verify_target_certificate,
    )

    # 1. DependencyPoset coordinate invariance, cycle rejection, Theorem A, Exchange, & T3
    with pytest.raises(ExtensionCalculusError):
        DependencyPoset.from_presentation(("a", "b"), {"a": ("b",), "b": ("a",)})

    tri = DependencyPoset.from_presentation(("a", "b", "c"), {"a": (), "b": ("a",), "c": ("a",)}, rank={"a": 0, "b": 1, "c": 1})
    assert verify_coordinate_invariance(tri, ("c", "b", "a", "a"), {"a": (), "b": ("a", "a"), "c": ("a",)}, {"a": 5, "b": 9, "c": 7}) is True

    def _coloring_carrier(dom: frozenset[str]):
        elems = sorted(dom)
        return tuple(
            make_realization({elems[i]: bool((mask >> i) & 1) for i in range(len(elems))})
            for mask in range(1 << len(elems))
        )

    presheaf = RealizationPresheaf(poset=tri, carrier_of=_coloring_carrier)
    dom_a = tri.domain({"a"})
    base_x = make_realization({"a": True})
    assert presheaf.verify_theorem_a(dom_a, ("b", "c"), base_x) is True
    assert presheaf.verify_theorem_a(dom_a, ("c", "b"), base_x) is True
    assert presheaf.verify_sibling_exchange(dom_a, "b", "c", base_x) is True
    assert presheaf.verify_frontier_factorization(dom_a, ("b", "c"), base_x) is True

    # Both formal falsifiers
    cf = conflict_falsifier_witness()
    assert cf["branch_12_count"] == 2 and cf["branch_13_count"] == 2 and cf["total_obstructed"] is True
    sf = sibling_transport_falsifier_witness()
    assert sf["base_s2_fiber_size"] == 2 and sf["post_s1_s2_fiber_size"] == 1
    assert sf["exchange_still_holds"] is True and sf["frontier_factorizes"] is False

    # Operator lattice & derived Frontier antichains across all 21 operators
    lat = derive_operator_lattice()
    assert len(lat.nodes) >= 22
    ac_report = verify_lattice_antichains()
    assert ac_report["covered_operator_count"] == 21 and ac_report["all_antichains_incomparable"] is True

    # Fine facet-level dependency poset vs. coarse whole-operator staging reconciliation
    from qsd import derive_facet_dependency_graph

    fg = derive_facet_dependency_graph()
    assert len(fg.nodes) == sum(1 for e in REGISTRY if e.claim_bearing)
    # Coarse whole-operator staging treats quad || cgr and cpl || saddle in epoch_ii_parallel:
    assert lat.poset.incomparable("quad", "cgr") is True
    assert lat.poset.incomparable("cpl", "saddle") is True
    # Fine facet-level graph recovers exact composite-facet precedence:
    assert fg.facet_precedes(
        ("quad", "pointer_pair", "sym2/midpoint_homophily_q"),
        ("cgr", "scale_morphism", "intertwiner/covariance_clumping_q"),
    ) is True
    assert fg.facet_precedes(
        ("cpl", "pointer_pair", "channel/onsager_casimir_rank_q"),
        ("saddle", "coupling_matrix", "desirability/linear_bellman_q"),
    ) is True
    assert fg.facet_precedes(
        ("Cl", "atom", "horn/least_fixed_point"),
        ("pol", "label", "partition/closed_vs_open"),
    ) is True
    assert fg.facet_precedes(
        ("neg", "atom", "polarity/involution"),
        ("pol", "label", "partition/closed_vs_open"),
    ) is True
    assert fg.facet_precedes(
        ("inv", "atom", "relational/total_inverse"),
        ("Cl", "atom", "relational/graph_closure"),
    ) is True
    assert fg.facet_precedes(
        ("transduce", "resource_state", "cone/prepaid_frame_update_q"),
        ("Cl", "atom", "weave/cross_epoch_embodied_v1"),
    ) is True
    # Standalone base facets remain incomparable across Epoch-II operators:
    assert fg.facet_incomparable(
        ("quad", "pointer_pair", "sym2/midpoint_homophily_q"),
        ("cgr", "scale_morphism", "intertwiner/defect_split_and_krylov_q"),
    ) is True
    assert fg.facet_incomparable(
        ("cpl", "pointer_pair", "channel/onsager_casimir_rank_q"),
        ("saddle", "game_tree", "minimax/tree_duality_q"),
    ) is True
    # Co-emergence link neg ≍ Cl preserved without forcing Cl < neg:
    assert fg.facet_precedes(
        ("Cl", "atom", "horn/least_fixed_point"),
        ("neg", "atom", "polarity/involution"),
    ) is False
    assert any(
        {c.left, c.right} == {
            ("Cl", "atom", "horn/least_fixed_point"),
            ("neg", "atom", "polarity/involution"),
        }
        for c in fg.coemergent_links
    )
    reconcile = fg.compare_with_coarse_operator_lattice(lat)
    assert reconcile["all_epoch_ii_have_standalone_base_facet"] is True
    assert len(fg.edges_between_operators("quad", "cgr")) == 1
    assert len(fg.edges_between_operators("cpl", "saddle")) == 1

    # Also verify team_coupling_bellman_defect with explicit coupling_pair=(R, A) perturbation
    des_w, _ = corridor_desirability_witness(length=5, gamma=Fraction(4, 5), weights=(1, 1))
    p_ii_base = ((0, Fraction(1, 2), 0), (Fraction(1, 2), 0, Fraction(1, 2)), (0, Fraction(1, 2), 0))
    p_ib_pert3 = ((Fraction(1, 4), 0), (0, 0), (0, Fraction(1, 2)))
    r_pert = ((Fraction(1, 4),), (Fraction(0),), (Fraction(0),))
    a_pert = ((Fraction(0),), (Fraction(1),), (Fraction(0),))
    tb_cpl = team_coupling_bellman_defect(
        p_ii_base,
        p_ib_pert3,
        Fraction(4, 5),
        des_w.composed_z_i,
        des_w.composed_z_b,
        coupling_pair=(r_pert, a_pert),
    )
    assert tb_cpl.superposition_broken is True

    # 2. Three-way D o N_theta routing & inert-load witness
    ilw = inert_load_routing_witness()
    assert ilw["labels_identical"] is True
    assert ilw["inert_load_route"] == "theta_op_factor"
    assert ilw["true_surface_rephrase_route"] == "surface_dial"

    base_op = OperationalStructure(("Cl",), "atom", "horn/least_fixed_point", ("p",), "True")
    modal_cand = OperationalStructure(("modal_diamond",), "atom", "modal/possibility", ("p",), "True")
    assert classify_variation(base_op, modal_cand) == "candidate_operation"

    # 3. 6-stage T -> A -> K -> O -> R -> S differential intake cascade (all 8 classes)
    with pytest.raises(TransductionRoutingError):
        classify_intake_stratum(StratumIntakeInput("s_bad", typed=False, effort=None))

    d_untyped = classify_intake_stratum(StratumIntakeInput("s0", typed=False, effort=EffortDeclaration(("r_v1",), 4)))
    d_alg = classify_intake_stratum(StratumIntakeInput("s1", typed=True, operator="not_in_sorts", carrier="atom", facet="x/y"))
    # NAF/naive is baseline_only (claim_bearing=False), so stage K classifies it as kernel_gap!
    d_ker = classify_intake_stratum(StratumIntakeInput("s2", typed=True, operator="Cl", carrier="atom", facet="NAF/naive"))
    d_def_owned = classify_intake_stratum(
        StratumIntakeInput("s3", typed=True, operator="Cl", carrier="atom", facet="horn/least_fixed_point", oracle_matches_gold=False, corpus_provenance_known=True)
    )
    d_def_unauth = classify_intake_stratum(
        StratumIntakeInput("s4", typed=True, operator="Cl", carrier="atom", facet="horn/least_fixed_point", oracle_matches_gold=False, corpus_provenance_known=False)
    )
    d_reach = classify_intake_stratum(
        StratumIntakeInput("s5", typed=True, operator="Cl", carrier="atom", facet="horn/least_fixed_point", cell_in_generator_reach=False)
    )
    d_dial = classify_intake_stratum(
        StratumIntakeInput("s6", typed=True, operator="Cl", carrier="atom", facet="horn/least_fixed_point", surface_residuals={"register_drift": Fraction(1, 5)}, surface_tolerance=Fraction(1, 20))
    )
    cert = TargetCertificate(
        stratum_id="s7",
        operator="Cl",
        carrier="atom",
        facet="horn/least_fixed_point",
        execute_recipe=lambda: (len(closure([Atom("p", ("a",))], [Rule((Atom("p", ("?x",)),), Atom("q", ("?x",)))])),),
        expected_verdicts=(2,),
        surface_residuals={"register_drift": Fraction(1, 50)},
        surface_tolerance=Fraction(1, 20),
    )
    assert verify_target_certificate(cert) is True
    d_cert = classify_intake_stratum(
        StratumIntakeInput("s7", typed=True, operator="Cl", carrier="atom", facet="horn/least_fixed_point", surface_residuals={"register_drift": Fraction(1, 50)}, surface_tolerance=Fraction(1, 20), certificate=cert)
    )

    disps = (d_untyped, d_alg, d_ker, d_def_owned, d_def_unauth, d_reach, d_dial, d_cert)
    assert [d.residual_class for d in disps] == [
        "untyped_at_effort", "algebra_gap", "kernel_gap", "corpus_defect",
        "proposed_corpus_defect", "reach_gap", "dial_gap", "target_certified",
    ]
    complete_ok, missing = verify_intake_completeness([f"s{i}" for i in range(8)], disps)
    assert complete_ok is True and missing == ()

    # 4. Developmental BUILD -> EXPRESS status & Output-Policy Conflict Capacity Law
    assert evaluate_round_status(DevelopmentalRound("R0", ("match", "cl1"), False, False)) == "unbuilt"
    assert evaluate_round_status(DevelopmentalRound("R0", ("match", "cl1"), True, True, readout_recomputes=True)) == "readout_recomputes"
    assert evaluate_round_status(DevelopmentalRound("R0", ("match", "cl1"), True, False)) == "computed_unexpressed"
    assert evaluate_round_status(DevelopmentalRound("R0", ("match", "cl1"), True, True)) == "expressed"

    pol_verdict = detect_policy_conflict([
        (("unproven_atom",), "closed_binary", "False"),
        (("unproven_atom",), "open_ternary", "Unknown"),
    ])
    assert pol_verdict.has_unkeyed_conflict is True
    assert pol_verdict.conflicting_states == (("unproven_atom",),)
    assert pol_verdict.resolved_when_keyed is True


def test_context_fiber_dispositions_specificity_modus_tollens_and_return_coherence() -> None:
    from qsd import (
        ContradictionError,
        DownwardDerivationPacket,
        ReturnCoherenceGate,
        classical_clause_consequence,
        evaluate_quantifier_alternation,
        ground_equational_congruence,
        rejoin_owner_complement,
        resolve_fiber_disposition,
        specificity_override_query,
        validate_downward_derivation_packet,
        verify_axis_admission_bar,
    )

    # 1. Context-Conditioned Fiber Dispositions & Axis-Admission Moving-Witness Bar
    r_move = resolve_fiber_disposition("polarity", "pos", "neg", {"closure_support": "present"})
    r_hold = resolve_fiber_disposition(
        "polarity", "pos", "neg", {"closure_support": "absent", "policy_partition": "open_ternary"}
    )
    assert r_move.disposition == "operative_MOVE" and r_move.relation == "MOVE"
    assert r_hold.disposition == "law_required_HOLD" and r_hold.relation == "HOLD"

    r_pol_hold = resolve_fiber_disposition(
        "policy_partition", "closed_binary", "open_ternary", {"closure_truth_state": "positive_entailed"}
    )
    r_pol_move = resolve_fiber_disposition(
        "policy_partition", "closed_binary", "open_ternary", {"closure_truth_state": "unsettled"}
    )
    assert r_pol_hold.relation == "HOLD" and r_pol_move.relation == "MOVE"

    r_cov = resolve_fiber_disposition("witness_cardinality", "one", "many", {})
    r_nc = resolve_fiber_disposition("carrier_kind", "ordering", "quantity", {})
    assert r_cov.disposition == "coverage_only_contextual_nonoperative"
    assert r_nc.disposition == "typed_non_comparable"

    bar_ok, missing_axes = verify_axis_admission_bar()
    assert bar_ok is True and missing_axes == ()

    # 2. Antecedent-Footprint Specificity Defeat (S_1 > S_2)
    f_k = Atom("k", ("x",))
    f_p = Atom("p", ("x",))
    f_fr = Atom("fr", ("x",))
    f_nu = Atom("nu", ("x",))
    c_pos = Atom("blue", ("x",), negated=False)
    c_neg = Atom("blue", ("x",), negated=True)

    base_rules = (
        Rule((f_k,), f_fr),
        Rule((f_p,), f_nu),
        Rule((f_fr,), c_pos),
    )
    # Competing specific rule fr & nu -> -blue (footprint {k, fr, p, nu} > {k, fr}) overrides +blue -> MOVE!
    lbl_neg, win_neg = specificity_override_query(
        (f_k, f_p), (*base_rules, Rule((f_fr, f_nu), c_neg)), c_pos
    )
    lbl_pos, _ = specificity_override_query(
        (f_k, f_p), (*base_rules, Rule((f_fr, f_nu), c_pos)), c_pos
    )
    assert lbl_neg == "False" and len(win_neg) == 1
    assert lbl_pos == "True"
    # Incomparable competing chains without a joint tie-breaker raise ContradictionError
    with pytest.raises(ContradictionError):
        specificity_override_query((f_k, f_p), (*base_rules, Rule((f_nu,), c_neg)), c_pos)

    # 3. Classical Modus Tollens & Disjunctive Case-Splitting
    mt_lbl, mt_trace = classical_clause_consequence(
        facts=(("q", False),),
        implications=((("p", True), ("q", True)),),
        disjunctions=(),
        query=("p", True),
    )
    assert mt_lbl == "False" and any("MT:" in s for s in mt_trace)

    cs_lbl, cs_trace = classical_clause_consequence(
        facts=(),
        implications=((("a", True), ("c", True)), (("b", True), ("c", True))),
        disjunctions=((("a", True), ("b", True)),),
        query=("c", True),
    )
    assert cs_lbl == "True" and any("CaseSplit:" in s for s in cs_trace)

    # 4. Nested Quantifier Alternation & Ground Equational Congruence
    fe_ok, fe_cert = evaluate_quantifier_alternation(("0", "1"), (("0", "0"), ("1", "1")), "forall_exists")
    ef_ok, ef_cert = evaluate_quantifier_alternation(("0", "1"), (("0", "0"), ("1", "1")), "exists_forall")
    assert fe_ok is True and "skolem_witness" in fe_cert
    assert ef_ok is False and "counter_skolem_x_per_y" in ef_cert

    assert ground_equational_congruence(
        equations=((("f", "a"), "b"), (("g", "b"), "c")),
        lhs_term=("g", ("f", "a")),
        rhs_term="c",
    ) is True
    assert ground_equational_congruence(
        equations=((("f", "a"), "b"),),
        lhs_term=("g", ("f", "a")),
        rhs_term="c",
    ) is False

    # 5. Contextual Owner Rejoin, Return-Coherence Gate, & Downward Derivation Packet
    owner = {"port": ("Cl", "pos"), "meta": "owner_42"}
    assert rejoin_owner_complement(lambda o: o["port"], owner, ("Cl", "pos")) == owner
    assert rejoin_owner_complement(lambda o: o["port"], owner, ("Cl", "neg")) is None

    noop_erasure_gate = ReturnCoherenceGate(True, True, True, factor_realized=False, measured_reach=True, carrier_usable=True)
    full_gate = ReturnCoherenceGate(True, True, True, factor_realized=True, measured_reach=True, carrier_usable=True)
    assert noop_erasure_gate.return_coherent_all_levels is True
    assert noop_erasure_gate.certified_semantic is False
    assert full_gate.certified_semantic is True

    bad_fc = DownwardDerivationPacket("prediction", ("Cl", "neg"), requires_factor_completeness=True, operation_space_equivalence_required=False)
    assert validate_downward_derivation_packet(bad_fc)[0] is False
    good_gen = DownwardDerivationPacket("generator", ("Cl", "neg"), depth_min=0, depth_max=1, claimed_cell_count=8)
    assert validate_downward_derivation_packet(good_gen)[0] is True


def test_three_seams_cross_epoch_weave_law_fiber_bundle_and_q_stability_bounds() -> None:
    from qsd import (
        CANONICAL_OPERATOR_LAW_FORMS,
        Component,
        InstantiationRule,
        KernelEntry,
        LawStatus,
        PointerTriggerRule,
        Port,
        RegistryError,
        Weave,
        WeaveNonStratifiableError,
        action,
        approximate_lumpability_horizon_bound,
        certify_perturbation_margin,
        op_norm_inf,
        verify_law_form_fiber_bundle,
        weave_closure,
        weave_strata,
    )

    # Seam 1: Cross-epoch discrete-embodied port weave (Horn -> PointerAction[transduce & saddle] -> Grounded)
    act_ok = action("pay_3", pre={"seed"}, delete={"seed"}, add={"done"}, cost=(3,), gain=(1,))
    act_over = action("pay_4", pre={"done"}, delete=set(), add={"extra"}, cost=(4,), gain=(0,))

    def _build_cross_epoch_weave(include_overdraft: bool, include_clobber: bool) -> Weave:
        h_facts = [Atom("req_a", ("u",))]
        if include_overdraft:
            h_facts.append(Atom("req_over", ("u",)))
        if include_clobber:
            h_facts.append(Atom("clobber_write", ("u",)))
        return Weave(
            components=(
                Component(
                    "h_plan",
                    "horn",
                    {
                        "facts": h_facts,
                        "rules": [Rule((Atom("req_a", ("?x",)),), Atom("run_a", ("?x",)))],
                    },
                ),
                Component(
                    "pa_cone",
                    "pointer_action",
                    {
                        "mode": "transduce",
                        "state": {"seed"},
                        "resources": (5,),
                        "export_predicate": "cone_status",
                        "iota": [
                            PointerTriggerRule(Atom("run_a", ("u",)), act_ok),
                            PointerTriggerRule(Atom("req_over", ("u",)), act_over),
                        ],
                    },
                ),
                Component(
                    "pa_coalition",
                    "pointer_action",
                    {
                        "mode": "saddle",
                        "masks": (0b1011, 0b1100, 0b0110),
                        "writes": (0b1001, 0b0100, 0b0010),
                        "protected": (0b1001, 0b0100, 0b0010),
                        "universe_bits": 4,
                        "export_predicate": "rescue_status",
                        "iota": [
                            PointerTriggerRule(Atom("clobber_write", ("u",)), (0, 0b0100, 0)),
                        ],
                    },
                ),
                Component(
                    "g_arbiter",
                    "grounded",
                    {
                        "arguments": ["deploy", "halt_cone", "halt_clobber"],
                        "attacks": [],
                        "iota": [
                            InstantiationRule(Atom("cone_status", ("breach",)), "halt_cone", ("deploy",)),
                            InstantiationRule(Atom("rescue_status", ("blocked",)), "halt_clobber", ("deploy",)),
                        ],
                        "export": {"deploy": "approved_deploy"},
                    },
                ),
            ),
            ports=(
                Port("h_plan", "pa_cone", "horn"),
                Port("h_plan", "pa_coalition", "horn"),
                Port("pa_cone", "g_arbiter", "pointer_action"),
                Port("pa_coalition", "g_arbiter", "pointer_action"),
            ),
        )

    w_clean = _build_cross_epoch_weave(False, False)
    assert weave_strata(w_clean) == [["h_plan"], ["pa_coalition", "pa_cone"], ["g_arbiter"]]
    out_clean = weave_closure(w_clean)
    assert Atom("cone_status", ("solvent",)) in out_clean["pa_cone"]
    assert Atom("rescue_status", ("rescued",)) in out_clean["pa_coalition"]
    assert Atom("approved_deploy", ("deploy",)) in out_clean["g_arbiter"]

    # Non-monotonicity of embodied ports: adding overdraft or cross-territory clobber blocks deploy!
    out_over = weave_closure(_build_cross_epoch_weave(True, False))
    assert Atom("cone_status", ("breach",)) in out_over["pa_cone"]
    assert Atom("approved_deploy", ("deploy",)) not in out_over["g_arbiter"]

    out_clob = weave_closure(_build_cross_epoch_weave(False, True))
    assert Atom("rescue_status", ("blocked",)) in out_clob["pa_coalition"]
    assert Atom("approved_deploy", ("deploy",)) not in out_clob["g_arbiter"]

    # Unindexed feedback loop into pointer_action raises WeaveNonStratifiableError
    w_cycle = Weave(
        components=(
            Component("h0", "horn", {"facts": [Atom("go", ("1",))], "rules": [Rule((Atom("pa_out", ("solvent",)),), Atom("loop", ("1",)))]}),
            Component("pa0", "pointer_action", {"mode": "transduce", "state": {"seed"}, "resources": (5,), "export_predicate": "pa_out", "iota": [PointerTriggerRule(Atom("go", ("1",)), act_ok)]}),
        ),
        ports=(Port("h0", "pa0", "horn"), Port("pa0", "h0", "pointer_action")),
    )
    with pytest.raises(WeaveNonStratifiableError):
        weave_closure(w_cycle)

    # Seam 2: Surjective Facet ->> Operator ->> LawForm fiber bundle check
    bundle_map = verify_law_form_fiber_bundle()
    assert set(bundle_map) == set(CANONICAL_OPERATOR_LAW_FORMS)
    for op, req_lws in CANONICAL_OPERATOR_LAW_FORMS.items():
        assert set(req_lws) <= set(bundle_map[op])
    # Falsifying a required law_form on an operator is rejected fail-loud
    bad_entry = KernelEntry(
        operator="neg",
        carrier="atom",
        facet="polarity/broken",
        module="epoch_i",
        oracle="negate",
        raises=("EpochIKernelError",),
        laws=(LawStatus("involution", "falsified", "contradicts required law"),),
    )
    with pytest.raises(RegistryError):
        verify_law_form_fiber_bundle((*REGISTRY, bad_entry))

    # Seam 3: Exact-Q l_inf operator norm, linear-horizon approximate lumpability, & perturbation margins
    pi = ((Fraction(1, 2), Fraction(1, 2), 0, 0), (0, 0, Fraction(1, 2), Fraction(1, 2)))
    # Slightly dispersive Markov-like row-contractive micro operator (||Phi||_inf == 1)
    phi = (
        (Fraction(7, 10), Fraction(2, 10), Fraction(1, 10), 0),
        (Fraction(2, 10), Fraction(6, 10), Fraction(2, 10), 0),
        (0, Fraction(1, 10), Fraction(7, 10), Fraction(2, 10)),
        (0, 0, Fraction(3, 10), Fraction(7, 10)),
    )
    phi_macro = ((Fraction(17, 20), Fraction(3, 20)), (Fraction(1, 20), Fraction(19, 20)))
    assert op_norm_inf(phi) == Fraction(1) and op_norm_inf(phi_macro) == Fraction(1)

    for horizon in (0, 1, 3, 6):
        verd = approximate_lumpability_horizon_bound(pi, phi, phi_macro, horizon=horizon)
        assert verd.non_expansive is True
        assert verd.linear_bound == Fraction(horizon) * verd.single_step_defect_inf
        assert verd.exact_horizon_defect_inf <= verd.linear_bound
        assert verd.bound_holds is True

    pm_ok = certify_perturbation_margin(
        resources=(5, 4), cost=(3, 2), cone_perturbation_radius=Fraction(3, 2),
        chimera_signal=Fraction(-2), signal_noise_radius=Fraction(1, 4),
    )
    assert pm_ok.cone_min_margin == Fraction(2) and pm_ok.cone_margin_certified is True
    assert pm_ok.signal_sign_certified is True

    pm_fail = certify_perturbation_margin(
        resources=(5, 4), cost=(3, 2), cone_perturbation_radius=Fraction(5, 2),
        chimera_signal=Fraction(1, 8), signal_noise_radius=Fraction(1, 4),
    )
    assert pm_fail.cone_margin_certified is False and pm_fail.signal_sign_certified is False


def test_abstract_heuristic_null_pair_example() -> None:
    example_path = RELEASE_ROOT / "examples" / "heuristic_null_pair.py"
    assert example_path.is_file()
    ns: dict[str, object] = {}
    exec(compile(example_path.read_text(encoding="utf-8"), str(example_path), "exec"), ns)
    horn_res = ns["build_marginal_matched_horn_pair"]()  # type: ignore[operator]
    rel_res = ns["verify_relational_uniqueness_and_deranged_codebook"]()  # type: ignore[operator]
    assert horn_res["original_label"] == "True" and horn_res["perturbed_label"] == "False"
    assert rel_res["ambiguous_candidates"] == 2 and rel_res["codebook_size"] == 30

