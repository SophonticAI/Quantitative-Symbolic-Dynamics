# Copyright (c) 2025-2026 Sophontic Inc. (Julian D. Michels).
# Licensed under the BSD 3-Clause License with Explicit Patent Reservation (no patent license granted); see ../LICENSE.

"""Abstract demonstration of QSD heuristic-null pair construction and uniqueness gating."""

from __future__ import annotations

from qsd import (
    CANONICAL_RELATIONAL_SYSTEM,
    Atom,
    Rule,
    apply_policy,
    check_partial_magma_associativity,
    closure,
    derive_grid,
    validate_relation_graph,
)


def build_marginal_matched_horn_pair() -> dict[str, object]:
    """Construct two Horn theories matched on surface marginals whose closure label flips."""
    rules = (
        Rule(premises=(Atom("q", ("u0",)),), conclusion=Atom("r", ("u0",))),
        Rule(premises=(Atom("p", ("u0",)),), conclusion=Atom("q", ("u0",))),
    )
    query = Atom("r", ("u0",))
    # Both instances have 2 facts, 0 negations, 2 rules, and the exact same query atom:
    original_facts = (Atom("p", ("u0",)), Atom("d1", ("u1",)))
    perturbed_facts = (Atom("d0", ("u0",)), Atom("d1", ("u1",)))

    orig_label = apply_policy(closure(original_facts, rules), query, mode="closed_binary")
    pert_label = apply_policy(closure(perturbed_facts, rules), query, mode="closed_binary")
    assert (orig_label, pert_label) == ("True", "False")

    # Any shallow heuristic reading only (fact_count, negation_count, rule_count, query.negated)
    # sees identical feature tuples on both sides and therefore achieves 0% strict-flip rate:
    surface_features = lambda facts: (
        len(facts),
        sum(1 for f in facts if f.negated),
        len(rules),
        query.negated,
    )
    assert surface_features(original_facts) == surface_features(perturbed_facts)
    grid = derive_grid(("Cl", "neg"), depth_min=0, depth_max=2)
    return {
        "obligation_cells": len(grid),
        "original_label": orig_label,
        "perturbed_label": pert_label,
        "marginal_invariant": surface_features(original_facts),
    }


def verify_relational_uniqueness_and_deranged_codebook() -> dict[str, object]:
    """Demonstrate strict-uniqueness gating and fixed-point-free codebook permutation."""
    magma = check_partial_magma_associativity(CANONICAL_RELATIONAL_SYSTEM.flat_composition_table)
    assert not magma.is_associative and magma.defined_triples == 15

    # Parallel paths u0->u1->u2 (grand_a) and u0->u2 (sibling_a) make u0->u2 valid but non-unique:
    ambiguous = validate_relation_graph(
        edges=(("u0", "u1"), ("u1", "u2"), ("u0", "u2")),
        edge_labels=("child_a", "child_a", "sibling_a"),
        query_edge=("u0", "u2"),
        target_label="grand_a",
        projection_key="reg_a",
    )
    unique = validate_relation_graph(
        edges=(("u0", "u1"), ("u1", "u2")),
        edge_labels=("child_a", "child_a"),
        query_edge=("u0", "u2"),
        target_label="grand_a",
        projection_key="reg_a",
    )
    assert ambiguous.ok is True and ambiguous.is_strictly_unique() is False
    assert unique.ok is True and unique.is_strictly_unique() is True

    # Deranged codebook permutation eliminates parallel e_k -> a_k index identity:
    labels = tuple(sorted(CANONICAL_RELATIONAL_SYSTEM.surface_to_meta))
    e_perm = tuple(range(len(labels)))
    a_perm = tuple((i + 7) % len(labels) for i in range(len(labels)))
    assert all(e_idx != a_idx for e_idx, a_idx in zip(e_perm, a_perm))
    return {"ambiguous_candidates": len(ambiguous.unique_answer_labels), "codebook_size": len(labels)}


if __name__ == "__main__":
    summary = {
        "horn_pair": build_marginal_matched_horn_pair(),
        "relational_gate": verify_relational_uniqueness_and_deranged_codebook(),
    }
    print(summary)
