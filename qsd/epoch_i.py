# Copyright (c) 2025-2026 Sophontic Inc. (Julian D. Michels).
# Licensed under the BSD 3-Clause License with Explicit Patent Reservation (no patent license granted); see ../LICENSE.

"""Epoch-I deductive, relational, non-monotonic, and constraint reference evaluators.

Provides zero-dependency, exact reference implementations for all fourteen
Epoch-I operators of Quantitative Symbolic Dynamics (`Cl`, `neg`, `inv`, `nf`,
`pi`, `match`, `compare`, `disj`, `sat`, `addr`, `pol`, `sup`, `exists`, `rho`),
including:
- Monotone Horn least-fixed-point closure, locally stratified Negation-as-Failure
  (Przymusinski perfect model), global consistency checking, and minimal-DAG proof provenance;
- Partial-magma relational composition, orientation inversion (`total_inverse`),
  canonical 10-element non-associative relational graph closure, and strict-uniqueness gating;
- Strict-order transitive closure, orientation anti-automorphism, 4-state qualitative
  operand morphism (`gt`, `lt`, `eq`, `distinct_incomparable`), and exact rational quantity
  threshold comparison;
- Dual-space closed finite constraint satisfaction (`schedule_satisfies` over injective
  ordered slot assignments and `selection_satisfies` over finite subset models), finite
  branch disjunction / live-option resolution, and scoped finite-set witness existence;
- Synchronous Dung grounded fixed-point stage traces (`GroundedStage`), involutive
  `AttackEdit` transitions & restoration certificates, and the executable `W1 ≡ W2`
  stratified-NAF / grounded-argumentation overlap verifier.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, permutations, product
import json
from typing import Any, Callable, Hashable, Iterable, Mapping, Sequence, TypeVar

from .pointer_action import PointerActionKernelError, q

T = TypeVar("T", bound=Hashable)


class EpochIKernelError(ValueError):
    """Malformed or ambiguous input to an Epoch-I QSD operator."""


class NonStratifiableError(EpochIKernelError):
    """Raised when a Horn NAF program's ground dependencies contain a negative cycle."""


class ContradictionError(EpochIKernelError):
    """Raised on sound evaluation paths when a theory derives both an atom and its negation."""


class MultiFreeVariableError(EpochIKernelError):
    """Raised on single-variable stratified grounding paths when a rule carries >1 free variable."""


class InconsistentOrderError(EpochIKernelError):
    """Raised when stated strict-order comparisons imply a cycle (`a > a`)."""


class ConstraintKernelError(EpochIKernelError):
    """Raised when a finite constraint model or query is malformed or escapes the closed universe."""


class BranchKernelError(EpochIKernelError):
    """Raised when a branch/disjunction query references items outside the declared branch universe."""


class SetKernelError(EpochIKernelError):
    """Raised when a scoped witness query escapes its declared finite universe."""


class QuantityKernelError(EpochIKernelError):
    """Raised when a named quantity comparison is malformed or references a missing item."""


@dataclass(frozen=True, order=True)
class Atom:
    """Typed ground or variable-bearing relational atom with explicit polarity."""

    predicate: str
    args: tuple[str, ...] = ()
    negated: bool = False

    def __post_init__(self) -> None:
        if not isinstance(self.predicate, str) or not self.predicate:
            raise EpochIKernelError("Atom predicate must be a non-empty string")
        object.__setattr__(self, "args", tuple(str(a) for a in self.args))
        if not isinstance(self.negated, bool):
            raise EpochIKernelError("Atom negated flag must be a bool")

    def with_negation(self, negated: bool) -> Atom:
        return Atom(self.predicate, self.args, negated)

    def substitute(self, bindings: Mapping[str, str]) -> Atom:
        return Atom(
            self.predicate,
            tuple(bindings.get(arg, arg) for arg in self.args),
            self.negated,
        )

    def free_vars(self) -> tuple[str, ...]:
        return tuple(a for a in self.args if a.startswith("?"))


@dataclass(frozen=True)
class Rule:
    """Definite or polarized Horn-style rule (`premises -> conclusion`).

    Variables are denoted by strings prefixed with `'?'` (e.g. `'?x'`).
    """

    premises: tuple[Atom, ...]
    conclusion: Atom

    def __post_init__(self) -> None:
        pts = tuple(self.premises)
        if not pts:
            raise EpochIKernelError("Rule requires at least one premise")
        object.__setattr__(self, "premises", pts)


# ---------------------------------------------------------------------------
# neg & match
# ---------------------------------------------------------------------------


def negate(atom: Atom) -> Atom:
    """`neg`: Polarity involution (`neg(neg(a)) == a`)."""

    return Atom(predicate=atom.predicate, args=atom.args, negated=not atom.negated)


def match_atoms(left: Atom, right: Atom) -> bool:
    """`match`: Polarity- and argument-sensitive equivalence on grounded atoms."""

    if any(a.startswith("?") for a in left.args + right.args):
        raise EpochIKernelError("match_atoms requires grounded (variable-free) atoms")
    return left == right


def collect_entities(atoms: Iterable[Atom]) -> frozenset[str]:
    """Extract all concrete (non-variable) entity identifiers appearing in `atoms`."""

    return frozenset(arg for atom in atoms for arg in atom.args if not arg.startswith("?"))


# ---------------------------------------------------------------------------
# Cl: monotone least-fixed-point closure & locally stratified NAF
# ---------------------------------------------------------------------------


def _unify_atom(pattern: Atom, ground: Atom, subst: dict[str, str]) -> dict[str, str] | None:
    if pattern.predicate != ground.predicate or pattern.negated != ground.negated:
        return None
    if len(pattern.args) != len(ground.args):
        return None
    out = dict(subst)
    for p_arg, g_arg in zip(pattern.args, ground.args):
        if p_arg.startswith("?"):
            prev = out.get(p_arg)
            if prev is not None and prev != g_arg:
                return None
            out[p_arg] = g_arg
        elif p_arg != g_arg:
            return None
    return out


def _instantiate_atom(pattern: Atom, subst: Mapping[str, str]) -> Atom:
    resolved: list[str] = []
    for arg in pattern.args:
        if arg.startswith("?"):
            if arg not in subst:
                raise EpochIKernelError(f"Unsafe rule conclusion contains unbound variable {arg!r}")
            resolved.append(subst[arg])
        else:
            resolved.append(arg)
    return Atom(predicate=pattern.predicate, args=tuple(resolved), negated=pattern.negated)


def closure(facts: Iterable[Atom], rules: Iterable[Rule] = ()) -> frozenset[Atom]:
    """`Cl`: Least fixed point of monotone rule application (`extensive`, `monotone`, `idempotent`).

    Independent of fact and rule presentation order.
    """

    known: set[Atom] = set()
    for fact in facts:
        if any(a.startswith("?") for a in fact.args):
            raise EpochIKernelError(f"Base fact {fact!r} must be ground")
        known.add(fact)
    rule_tuple = tuple(rules)

    changed = True
    while changed:
        changed = False
        snapshot = tuple(sorted(known))
        for rule in rule_tuple:
            substs: list[dict[str, str]] = [{}]
            for premise in rule.premises:
                next_substs: list[dict[str, str]] = []
                for subst in substs:
                    for candidate in snapshot:
                        merged = _unify_atom(premise, candidate, subst)
                        if merged is not None:
                            next_substs.append(merged)
                substs = next_substs
                if not substs:
                    break
            for subst in substs:
                derived = _instantiate_atom(rule.conclusion, subst)
                if derived not in known:
                    known.add(derived)
                    changed = True
    return frozenset(known)


def _naf_premise_holds(premise: Atom, derived: set[Atom], *, naf_enabled: bool) -> bool:
    if premise in derived:
        return True
    if not naf_enabled or not premise.negated:
        return False
    return premise.with_negation(False) not in derived


def closure_naive_naf(
    facts: Iterable[Atom],
    rules: Iterable[Rule],
    entities: Iterable[str] | None = None,
) -> frozenset[Atom]:
    """Rule-order-dependent unstratified NAF evaluation (`status='baseline_only'`, `claim_bearing=False`).

    Evaluates negated premises against the in-progress closure without retraction;
    exposed exclusively as an audit baseline demonstrating why claim-bearing defeasible
    deduction requires `closure_stratified`.
    """

    derived: set[Atom] = set()
    for fact in facts:
        if any(a.startswith("?") for a in fact.args):
            raise EpochIKernelError(f"Base fact {fact!r} must be ground")
        derived.add(fact)
    ent_list = sorted(set(entities) if entities is not None else collect_entities(derived))
    rule_list = list(rules)

    changed = True
    while changed:
        changed = False
        for rule in rule_list:
            free = sorted({v for atom in (*rule.premises, rule.conclusion) for v in atom.free_vars()})
            if not free:
                if all(_naf_premise_holds(p, derived, naf_enabled=True) for p in rule.premises):
                    if rule.conclusion not in derived:
                        derived.add(rule.conclusion)
                        changed = True
                continue
            if len(free) > 1:
                continue
            var = free[0]
            for ent in ent_list:
                b = {var: ent}
                bps = [p.substitute(b) for p in rule.premises]
                if all(_naf_premise_holds(p, derived, naf_enabled=True) for p in bps):
                    bc = rule.conclusion.substitute(b)
                    if bc not in derived:
                        derived.add(bc)
                        changed = True
    return frozenset(derived)


def _stratify_by(rule_list: list[Rule], key_fn: Callable[[Atom], Hashable]) -> tuple[tuple[Rule, ...], ...]:
    keys: set[Hashable] = set()
    for rule in rule_list:
        keys.add(key_fn(rule.conclusion))
        for premise in rule.premises:
            keys.add(key_fn(premise))
            if premise.negated:
                keys.add(key_fn(premise.with_negation(False)))
    stratum: dict[Hashable, int] = {k: 0 for k in keys}
    bound = len(keys)

    changed = True
    while changed:
        changed = False
        for rule in rule_list:
            ckey = key_fn(rule.conclusion)
            for premise in rule.premises:
                required = stratum[key_fn(premise)]
                if premise.negated:
                    required = max(required, stratum[key_fn(premise.with_negation(False))] + 1)
                if stratum[ckey] < required:
                    stratum[ckey] = required
                    changed = True
                    if stratum[ckey] > bound:
                        raise NonStratifiableError(
                            f"Negative cycle through predicate {rule.conclusion.predicate!r}: "
                            "no stratified evaluation order exists"
                        )

    buckets: dict[int, list[Rule]] = {}
    for rule in rule_list:
        buckets.setdefault(stratum[key_fn(rule.conclusion)], []).append(rule)
    return tuple(tuple(buckets[level]) for level in sorted(buckets))


def stratify_predicates(rules: Iterable[Rule]) -> tuple[tuple[Rule, ...], ...]:
    """Predicate-grain stratification keyed on `(predicate, negated)`."""

    return _stratify_by(list(rules), lambda atom: (atom.predicate, atom.negated))


def _ground_rules(rules: Iterable[Rule], entities: Iterable[str]) -> list[Rule]:
    ent_list = sorted(set(entities))
    grounded: list[Rule] = []
    for rule in rules:
        free = sorted({v for atom in (*rule.premises, rule.conclusion) for v in atom.free_vars()})
        if not free:
            grounded.append(rule)
            continue
        if len(free) > 1:
            raise MultiFreeVariableError(
                f"Stratified single-variable Horn grounding supports at most 1 free variable; "
                f"got {free!r} in {rule!r}"
            )
        var = free[0]
        for ent in ent_list:
            b = {var: ent}
            grounded.append(
                Rule(
                    tuple(p.substitute(b) for p in rule.premises),
                    rule.conclusion.substitute(b),
                )
            )
    return grounded


def stratify_ground(rules: Iterable[Rule], entities: Iterable[str]) -> tuple[tuple[Rule, ...], ...]:
    """Local stratification (Przymusinski) over ground signed atoms `(predicate, args, negated)`.

    Accepts every predicate-stratifiable program plus two-argument relational programs whose
    predicate dependency graph cycles only across distinct entity tuples; rejects genuine
    ground-level negative cycles fail-loud (`NonStratifiableError`).
    """

    return _stratify_by(
        _ground_rules(rules, entities),
        lambda atom: (atom.predicate, atom.args, atom.negated),
    )


def closure_stratified(
    facts: Iterable[Atom],
    rules: Iterable[Rule] = (),
    entities: Iterable[str] | None = None,
) -> frozenset[Atom]:
    """Sound, rule-order-independent NAF closure (unique perfect model of locally stratified rules)."""

    derived: set[Atom] = set()
    for fact in facts:
        if any(a.startswith("?") for a in fact.args):
            raise EpochIKernelError(f"Base fact {fact!r} must be ground")
        derived.add(fact)
    ent_set = set(entities) if entities is not None else set(collect_entities(derived))
    for rule in rules:
        ent_set |= collect_entities((*rule.premises, rule.conclusion))
    for bucket in stratify_ground(rules, ent_set):
        derived = set(closure_naive_naf(derived, bucket, ent_set))
    return frozenset(derived)


def _assert_globally_consistent(derived: Iterable[Atom]) -> None:
    known = set(derived)
    for atom in known:
        if atom.negated and atom.with_negation(False) in known:
            pos = atom.with_negation(False)
            raise ContradictionError(
                f"Inconsistent closure derives both {pos!r} and its negation"
            )


def query_stratified(
    facts: Iterable[Atom],
    rules: Iterable[Rule],
    query: Atom,
    *,
    entities: Iterable[str] | None = None,
    mode: str = "open_ternary",
) -> str:
    """Evaluate `query` over the locally stratified perfect model with global consistency gating."""

    derived = closure_stratified(facts, rules, entities)
    _assert_globally_consistent(derived)
    pos = query.with_negation(False)
    neg = query.with_negation(True)
    if mode not in {"open_ternary", "closed_binary"}:
        raise EpochIKernelError(f"Unsupported policy partition mode {mode!r}")
    if pos in derived:
        return "False" if query.negated else "True"
    if neg in derived:
        return "True" if query.negated else "False"
    if mode == "open_ternary":
        return "Unknown"
    return "True" if query.negated else "False"


def closure_with_provenance(
    facts: Iterable[Atom],
    rules: Iterable[Rule] = (),
    entities: Iterable[str] | None = None,
    *,
    naf_enabled: bool = False,
) -> tuple[frozenset[Atom], dict[Atom, tuple[Rule, tuple[Atom, ...]]]]:
    """Forward-chain while recording deterministic first-derivation `(rule, ground_premises)` provenance."""

    derived: set[Atom] = set()
    for fact in facts:
        if any(a.startswith("?") for a in fact.args):
            raise EpochIKernelError(f"Base fact {fact!r} must be ground")
        derived.add(fact)
    ent_list = sorted(set(entities) if entities is not None else collect_entities(derived))
    prov: dict[Atom, tuple[Rule, tuple[Atom, ...]]] = {}
    rule_list = list(rules)

    changed = True
    while changed:
        changed = False
        for rule in rule_list:
            free = sorted({v for atom in (*rule.premises, rule.conclusion) for v in atom.free_vars()})
            if not free:
                if all(_naf_premise_holds(p, derived, naf_enabled=naf_enabled) for p in rule.premises):
                    if rule.conclusion not in derived:
                        derived.add(rule.conclusion)
                        prov.setdefault(rule.conclusion, (rule, tuple(rule.premises)))
                        changed = True
                continue
            if len(free) > 1:
                raise MultiFreeVariableError(
                    f"Provenance recorder supports at most 1 free variable per rule; got {free!r}"
                )
            var = free[0]
            for ent in ent_list:
                b = {var: ent}
                bps = tuple(p.substitute(b) for p in rule.premises)
                if all(_naf_premise_holds(p, derived, naf_enabled=naf_enabled) for p in bps):
                    bc = rule.conclusion.substitute(b)
                    if bc not in derived:
                        derived.add(bc)
                        prov.setdefault(bc, (rule, bps))
                        changed = True
    return frozenset(derived), prov


def closure_with_provenance_stratified(
    facts: Iterable[Atom],
    rules: Iterable[Rule] = (),
    entities: Iterable[str] | None = None,
) -> tuple[frozenset[Atom], dict[Atom, tuple[Rule, tuple[Atom, ...]]]]:
    """Bucket-by-bucket stratified NAF closure with exact minimal-DAG provenance."""

    derived_set: set[Atom] = set(facts)
    ent_set = set(entities) if entities is not None else set(collect_entities(derived_set))
    for rule in rules:
        ent_set |= collect_entities((*rule.premises, rule.conclusion))
    prov: dict[Atom, tuple[Rule, tuple[Atom, ...]]] = {}
    for bucket in stratify_ground(rules, ent_set):
        step_closed, bucket_prov = closure_with_provenance(
            derived_set, bucket, ent_set, naf_enabled=True
        )
        derived_set = set(step_closed)
        prov.update(bucket_prov)
    _assert_globally_consistent(derived_set)
    return frozenset(derived_set), prov


def minimal_support_dag(
    base_facts: Iterable[Atom],
    provenance: Mapping[Atom, tuple[Rule, tuple[Atom, ...]]],
    target: Atom,
) -> tuple[Atom, ...]:
    """Extract the topologically ordered minimal support DAG ending at `target`."""

    base = set(base_facts)
    if target not in base and target not in provenance:
        return ()
    order: list[Atom] = []
    seen: set[Atom] = set()

    def _visit(atom: Atom) -> None:
        if atom in seen:
            return
        seen.add(atom)
        entry = provenance.get(atom)
        if entry is not None:
            _, prems = entry
            for prem in prems:
                _visit(prem)
        order.append(atom)

    _visit(target)
    return tuple(order)


# ---------------------------------------------------------------------------
# inv & partial-magma relational closure (`RelationalSystem`)
# ---------------------------------------------------------------------------


def invert_relation(relation: Iterable[tuple[T, T]]) -> frozenset[tuple[T, T]]:
    """`inv`: Orientation involution (`inv(inv(R)) == R`)."""

    return frozenset((y, x) for x, y in relation)


def compose_relation(
    left: Iterable[tuple[T, T]], right: Iterable[tuple[T, T]]
) -> frozenset[tuple[T, T]]:
    """Relational composition `left o right = {(x, z) | exists y: (x, y) in left and (y, z) in right}`."""

    r_by_head: dict[T, set[T]] = {}
    for y, z in right:
        r_by_head.setdefault(y, set()).add(z)
    out: set[tuple[T, T]] = set()
    for x, y in left:
        for z in r_by_head.get(y, ()):
            out.add((x, z))
    return frozenset(out)


@dataclass(frozen=True)
class MagmaAssociativityVerdict:
    """Result of auditing a finite partial binary composition table for associativity."""

    is_associative: bool
    defined_triples: int
    violating_triples: tuple[tuple[str, str, str, str, str], ...]


def check_partial_magma_associativity(
    table: Mapping[tuple[str, str], str],
) -> MagmaAssociativityVerdict:
    """Check `(a o b) o c == a o (b o c)` across all triples where both bracketings are defined."""

    symbols = sorted({s for pair in table for s in pair} | set(table.values()))
    defined = 0
    violations: list[tuple[str, str, str, str, str]] = []
    for a in symbols:
        for b in symbols:
            ab = table.get((a, b))
            if ab is None:
                continue
            for c in symbols:
                bc = table.get((b, c))
                if bc is None:
                    continue
                lhs = table.get((ab, c))
                rhs = table.get((a, bc))
                if lhs is not None and rhs is not None:
                    defined += 1
                    if lhs != rhs:
                        violations.append((a, b, c, lhs, rhs))
    return MagmaAssociativityVerdict(
        is_associative=(len(violations) == 0),
        defined_triples=defined,
        violating_triples=tuple(violations),
    )


def compose_chain_all_bracketings(
    table: Mapping[tuple[str, str], str], chain: Sequence[str]
) -> frozenset[str]:
    """Evaluate all binary parenthesizations of `chain` under partial magma `table`."""

    seq = tuple(chain)
    if not seq:
        raise EpochIKernelError("Chain must be non-empty")
    memo: dict[tuple[int, int], frozenset[str]] = {}

    def _eval(lo: int, hi: int) -> frozenset[str]:
        if (lo, hi) in memo:
            return memo[(lo, hi)]
        if lo == hi:
            res = frozenset({seq[lo]})
        else:
            acc: set[str] = set()
            for mid in range(lo, hi):
                left_vals = _eval(lo, mid)
                right_vals = _eval(mid + 1, hi)
                for lv in left_vals:
                    for rv in right_vals:
                        prod_val = table.get((lv, rv))
                        if prod_val is not None:
                            acc.add(prod_val)
            res = frozenset(acc)
        memo[(lo, hi)] = res
        return res

    return _eval(0, len(seq) - 1)


def compose_chain_strict_unique(
    table: Mapping[tuple[str, str], str], chain: Sequence[str]
) -> str:
    """Sound per-instance relational reducer when `table` is non-associative."""

    outcomes = compose_chain_all_bracketings(table, chain)
    if len(outcomes) != 1:
        raise EpochIKernelError(
            f"Chain {tuple(chain)!r} is not strictly unique under partial magma: {sorted(outcomes)!r}"
        )
    return next(iter(outcomes))


@dataclass(frozen=True)
class RelationalSystem:
    """Typed multi-operator relational algebra (`nf`, `inv`, `Cl/o`, `pi`) over labeled graphs.

    `surface_to_meta` realizes `nf` (surface quotient onto canonical meta-relations);
    `inverse_rules` + `symmetric_relations` realize `inv` (`total_inverse`);
    `composition_rules` feeds `close_relation_graph` (union over all associations + inverse step);
    `meta_to_surface` realizes `pi` keyed by `projection_key`.
    """

    surface_to_meta: Mapping[str, str]
    meta_to_surface: Mapping[str, Mapping[str, str]]
    composition_rules: Mapping[str, Mapping[str, str]]
    inverse_rules: Mapping[str, str]
    symmetric_relations: frozenset[str]

    @property
    def flat_composition_table(self) -> dict[tuple[str, str], str]:
        return {
            (a, b): c
            for a, row in self.composition_rules.items()
            for b, c in row.items()
        }


CANONICAL_RELATIONAL_SYSTEM = RelationalSystem(
    surface_to_meta={
        "child_a": "child",
        "child_b": "child",
        "inv_child_a": "inv-child",
        "inv_child_b": "inv-child",
        "partner_a": "partner",
        "partner_b": "partner",
        "sibling_a": "sibling",
        "sibling_b": "sibling",
        "grand_a": "grand",
        "grand_b": "grand",
        "inv_grand_a": "inv-grand",
        "inv_grand_b": "inv-grand",
        "affinal_a": "affinal",
        "affinal_b": "affinal",
        "inv_affinal_a": "inv-affinal",
        "inv_affinal_b": "inv-affinal",
        "collateral_a": "collateral",
        "collateral_b": "collateral",
        "inv_collateral_a": "inv-collateral",
        "inv_collateral_b": "inv-collateral",
        # Identity aliases on canonical meta names so meta atoms re-ingest idempotently
        "child": "child",
        "inv-child": "inv-child",
        "partner": "partner",
        "sibling": "sibling",
        "grand": "grand",
        "inv-grand": "inv-grand",
        "affinal": "affinal",
        "inv-affinal": "inv-affinal",
        "collateral": "collateral",
        "inv-collateral": "inv-collateral",
    },
    meta_to_surface={
        "child": {"reg_a": "child_a", "reg_b": "child_b"},
        "inv-child": {"reg_a": "inv_child_a", "reg_b": "inv_child_b"},
        "partner": {"reg_a": "partner_a", "reg_b": "partner_b"},
        "sibling": {"reg_a": "sibling_a", "reg_b": "sibling_b"},
        "grand": {"reg_a": "grand_a", "reg_b": "grand_b"},
        "inv-grand": {"reg_a": "inv_grand_a", "reg_b": "inv_grand_b"},
        "affinal": {"reg_a": "affinal_a", "reg_b": "affinal_b"},
        "inv-affinal": {"reg_a": "inv_affinal_a", "reg_b": "inv_affinal_b"},
        "collateral": {"reg_a": "collateral_a", "reg_b": "collateral_b"},
        "inv-collateral": {"reg_a": "inv_collateral_a", "reg_b": "inv_collateral_b"},
    },
    composition_rules={
        "child": {
            "child": "grand",
            "partner": "affinal",
            "sibling": "child",
            "inv-collateral": "sibling",
            "inv-grand": "inv-child",
        },
        "inv-child": {
            "child": "sibling",
            "inv-child": "inv-grand",
            "sibling": "inv-collateral",
        },
        "partner": {
            "inv-child": "inv-affinal",
            "grand": "grand",
            "child": "child",
        },
        "sibling": {
            "sibling": "sibling",
            "inv-grand": "inv-grand",
            "child": "collateral",
            "inv-child": "inv-child",
        },
        "grand": {
            "sibling": "grand",
        },
    },
    inverse_rules={
        "child": "inv-child",
        "inv-child": "child",
        "grand": "inv-grand",
        "inv-grand": "grand",
        "collateral": "inv-collateral",
        "inv-collateral": "collateral",
        "affinal": "inv-affinal",
        "inv-affinal": "affinal",
    },
    symmetric_relations=frozenset({"sibling", "partner"}),
)


def normalize_relation_label(label: str) -> str:
    return str(label).strip().lower()


def total_inverse(
    meta_relation: str,
    system: RelationalSystem = CANONICAL_RELATIONAL_SYSTEM,
) -> str | None:
    """Unified `inv` map over `system`: involution everywhere, anti-automorphism where defined."""

    if meta_relation in system.inverse_rules:
        return system.inverse_rules[meta_relation]
    if meta_relation in system.symmetric_relations:
        return meta_relation
    return None


def project_relation(
    meta_relation: str,
    projection_key: str,
    system: RelationalSystem = CANONICAL_RELATIONAL_SYSTEM,
) -> str | None:
    """Keyed `pi` projection from canonical `meta_relation` onto `projection_key` register."""

    key = projection_key.strip().lower()
    return system.meta_to_surface.get(meta_relation, {}).get(key)


def close_relation_graph(
    edges: Iterable[tuple[str, str]],
    edge_labels: Iterable[str],
    system: RelationalSystem = CANONICAL_RELATIONAL_SYSTEM,
) -> dict[tuple[str, str], frozenset[str]]:
    """Monotone set-accumulating relational graph closure (union over all associations + inverses)."""

    graph: dict[tuple[str, str], set[str]] = {}
    for (left, right), raw_label in zip(edges, edge_labels):
        meta = system.surface_to_meta.get(normalize_relation_label(raw_label))
        if meta is not None:
            graph.setdefault((str(left), str(right)), set()).add(meta)

    changed = True
    while changed:
        changed = False
        snapshot = [(edge, rel) for edge, rels in graph.items() for rel in sorted(rels)]
        for (left, right), rel in snapshot:
            inv_rel = total_inverse(rel, system)
            if inv_rel is not None:
                bucket = graph.setdefault((right, left), set())
                if inv_rel not in bucket:
                    bucket.add(inv_rel)
                    changed = True

        snapshot = [(edge, rel) for edge, rels in graph.items() for rel in sorted(rels)]
        outgoing: dict[str, list[tuple[str, str]]] = {}
        for (left, right), rel in snapshot:
            outgoing.setdefault(left, []).append((right, rel))

        for (left, mid), r1 in snapshot:
            for right, r2 in outgoing.get(mid, ()):
                if left == right:
                    continue
                composed = system.composition_rules.get(r1, {}).get(r2)
                if composed is not None:
                    bucket = graph.setdefault((left, right), set())
                    if composed not in bucket:
                        bucket.add(composed)
                        changed = True

    return {edge: frozenset(rels) for edge, rels in sorted(graph.items())}


@dataclass(frozen=True)
class RelationalValidation:
    """Claim-grain validation of a relational graph query under strict-uniqueness gating."""

    ok: bool
    predicted: str | None
    target: str
    meta_relation: str | None
    reason: str | None = None
    unique_answer_labels: frozenset[str] = frozenset()
    is_unique: bool = False

    def is_strictly_unique(self, target: str | None = None) -> bool:
        if not self.is_unique:
            return False
        expected = target if target is not None else self.target
        return self.unique_answer_labels == frozenset({expected})


def validate_relation_graph(
    edges: Iterable[tuple[str, str]],
    edge_labels: Iterable[str],
    query_edge: tuple[str, str],
    target_label: str,
    projection_key: str,
    system: RelationalSystem = CANONICAL_RELATIONAL_SYSTEM,
) -> RelationalValidation:
    """Evaluate a labeled relational graph and check strict uniqueness on `query_edge`."""

    target = normalize_relation_label(target_label)
    closed = close_relation_graph(edges, edge_labels, system)
    q_edge = (str(query_edge[0]), str(query_edge[1]))
    metas = closed.get(q_edge, frozenset())
    if not metas:
        return RelationalValidation(
            ok=False,
            predicted=None,
            target=target,
            meta_relation=None,
            reason="query edge not derivable from graph closure",
        )
    candidates = frozenset(
        surf
        for meta in metas
        for surf in (project_relation(meta, projection_key, system),)
        if surf is not None
    )
    is_unique = len(candidates) == 1
    meta_str = "|".join(sorted(metas))
    if target in candidates:
        return RelationalValidation(
            ok=True,
            predicted=target,
            target=target,
            meta_relation=meta_str,
            unique_answer_labels=candidates,
            is_unique=is_unique,
        )
    return RelationalValidation(
        ok=False,
        predicted="|".join(sorted(candidates)) if candidates else None,
        target=target,
        meta_relation=meta_str,
        reason="composition does not match target",
        unique_answer_labels=candidates,
        is_unique=is_unique,
    )


# ---------------------------------------------------------------------------
# nf & pi: quotient normal form & coordinate projection
# ---------------------------------------------------------------------------


def normal_form(classes: Sequence[Iterable[T]], element: T) -> T:
    """`nf`: Canonical equivalence-class representative (`nf(nf(x)) == nf(x)`)."""

    first_seen: list[T] = []
    seen_index: dict[T, int] = {}
    parent: list[int] = []

    def _find(idx: int) -> int:
        while parent[idx] != idx:
            parent[idx] = parent[parent[idx]]
            idx = parent[idx]
        return idx

    def _union(idx_a: int, idx_b: int) -> None:
        ra, rb = _find(idx_a), _find(idx_b)
        if ra != rb:
            if ra < rb:
                parent[rb] = ra
            else:
                parent[ra] = rb

    for block in classes:
        members = tuple(block)
        if not members:
            continue
        block_indices: list[int] = []
        for item in members:
            if item not in seen_index:
                seen_index[item] = len(first_seen)
                first_seen.append(item)
                parent.append(len(parent))
            block_indices.append(seen_index[item])
        head = block_indices[0]
        for idx in block_indices[1:]:
            _union(head, idx)

    if element not in seen_index:
        return element
    return first_seen[_find(seen_index[element])]


def project(
    state: Mapping[str, T], key: str, base: Mapping[str, T] | None = None
) -> dict[str, T]:
    """`pi`: Idempotent coordinate projection (`project(project(s, k, b), k, b) == project(s, k, b)`)."""

    if key not in state:
        raise EpochIKernelError(f"Projection key {key!r} missing from state")
    if base is None:
        return {key: state[key]}
    out = dict(base)
    out[key] = state[key]
    return out


# ---------------------------------------------------------------------------
# compare: qualitative 4-state strict order & exact rational quantity comparison
# ---------------------------------------------------------------------------

QUALITATIVE_OPERAND_STATES = ("gt", "lt", "eq", "distinct_incomparable")
BOOLEAN_ORDER_DIRECTIONS = ("gt", "lt", "ge", "le")


def transitive_order_closure(pairs: Iterable[tuple[T, T]]) -> frozenset[tuple[T, T]]:
    """Monotone transitive closure of strict `a > b` pairs; raises `InconsistentOrderError` on cycles."""

    derived: set[tuple[T, T]] = set(pairs)
    changed = True
    while changed:
        changed = False
        snapshot = list(derived)
        for a, b in snapshot:
            for c, d in snapshot:
                if b == c and (a, d) not in derived:
                    derived.add((a, d))
                    changed = True
    for a, b in derived:
        if a == b:
            raise InconsistentOrderError(f"Strict ordering graph contains a cycle through {a!r}")
    return frozenset(derived)


def invert_order(pairs: Iterable[tuple[T, T]]) -> frozenset[tuple[T, T]]:
    """Reverse orientation of every strict-order comparison (`invert_order(Cl(P)) == Cl(invert_order(P))`)."""

    return frozenset((b, a) for a, b in pairs)


def compare_order_closure(
    strict_gt_edges: Iterable[tuple[T, T]], lhs: T, rhs: T
) -> str:
    """`compare` over strict DAG ordering edges: returns `'gt'`, `'lt'`, or `'unknown'`."""

    closed = transitive_order_closure(strict_gt_edges)
    if lhs == rhs:
        return "unknown"
    if (lhs, rhs) in closed:
        return "gt"
    if (rhs, lhs) in closed:
        return "lt"
    return "unknown"


def qualitative_operand_state(
    strict_gt_edges: Iterable[tuple[T, T]], lhs: T, rhs: T
) -> str:
    """Four-state qualitative morphism (`'gt'`, `'lt'`, `'eq'`, `'distinct_incomparable'`)."""

    closed = transitive_order_closure(strict_gt_edges)
    if lhs == rhs:
        return "eq"
    if (lhs, rhs) in closed:
        return "gt"
    if (rhs, lhs) in closed:
        return "lt"
    return "distinct_incomparable"


def boolean_order_query(state: str, direction: str) -> bool:
    """Canonical Boolean query morphism over `QUALITATIVE_OPERAND_STATES`."""

    if state not in QUALITATIVE_OPERAND_STATES:
        raise EpochIKernelError(f"Unknown qualitative operand state {state!r}")
    if direction not in BOOLEAN_ORDER_DIRECTIONS:
        raise EpochIKernelError(f"Unknown Boolean ordering direction {direction!r}")
    if direction == "gt":
        return state == "gt"
    if direction == "lt":
        return state == "lt"
    if direction == "ge":
        return state in {"gt", "eq"}
    return state in {"lt", "eq"}


def compare_order_boolean(
    strict_gt_edges: Iterable[tuple[T, T]], lhs: T, direction: str, rhs: T
) -> bool:
    """Evaluate `gt/lt/ge/le` over strict-order closure plus operand identity."""

    return boolean_order_query(qualitative_operand_state(strict_gt_edges, lhs, rhs), direction)


def compare_values(lhs: object, rhs: object, direction: str = "gt") -> bool:
    """`compare`: Exact rational comparison across `('gt', 'lt', 'ge', 'le', 'eq')`."""

    a, b = q(lhs), q(rhs)
    if direction == "gt":
        return a > b
    if direction == "lt":
        return a < b
    if direction == "ge":
        return a >= b
    if direction == "le":
        return a <= b
    if direction == "eq":
        return a == b
    raise EpochIKernelError(f"Unsupported comparison direction {direction!r}")


def compare_named_quantity(
    quantities: Mapping[str, object],
    left: str,
    relation: str,
    *,
    right: str | None = None,
    threshold: object | None = None,
) -> bool:
    """Compare one named exact rational quantity against a reference item or fixed threshold."""

    if (right is None) == (threshold is None):
        raise QuantityKernelError("compare_named_quantity requires exactly one of right or threshold")
    if left not in quantities:
        raise QuantityKernelError(f"Missing left quantity {left!r}")
    lhs = q(quantities[left])
    if right is not None:
        if right not in quantities:
            raise QuantityKernelError(f"Missing right quantity {right!r}")
        rhs = q(quantities[right])
    else:
        rhs = q(threshold)
    rel = relation.strip().lower()
    if rel not in {"gt", "lt", "ge", "le", "eq"}:
        raise QuantityKernelError(f"Unknown quantity relation {relation!r}")
    return compare_values(lhs, rhs, rel)


# ---------------------------------------------------------------------------
# disj, sat (general + dual schedule/selection facets), exists
# ---------------------------------------------------------------------------


def branch_disj(
    branches: Iterable[Mapping[str, object]],
    predicate: Callable[[Mapping[str, object]], bool],
) -> bool:
    """`disj`: True iff at least one non-eliminated branch satisfies `predicate`."""

    live = [b for b in branches if not bool(b.get("eliminated", False))]
    return any(bool(predicate(b)) for b in live)


def _require_subset_strings(universe: frozenset[str], subset: frozenset[str], *, field: str, err_cls: type[Exception]) -> None:
    outside = subset - universe
    if outside:
        raise err_cls(f"{field} outside closed universe: {sorted(outside)!r}")


def active_true_branches(
    branches: Iterable[str],
    true_branches: Iterable[str],
    query_branches: Iterable[str],
) -> frozenset[str]:
    b_set = frozenset(str(x) for x in branches)
    t_set = frozenset(str(x) for x in true_branches)
    q_set = frozenset(str(x) for x in query_branches)
    _require_subset_strings(b_set, t_set, field="true_branches", err_cls=BranchKernelError)
    _require_subset_strings(b_set, q_set, field="query_branches", err_cls=BranchKernelError)
    return frozenset(b_set & t_set & q_set)


def disjunction_exists(
    branches: Iterable[str],
    true_branches: Iterable[str],
    query_branches: Iterable[str],
) -> bool:
    """Closed finite-branch disjunction truth: true iff at least one queried branch is true."""

    return bool(active_true_branches(branches, true_branches, query_branches))


def live_options(options: Iterable[str], eliminated: Iterable[str]) -> frozenset[str]:
    opt_set = frozenset(str(x) for x in options)
    elim_set = frozenset(str(x) for x in eliminated)
    _require_subset_strings(opt_set, elim_set, field="eliminated", err_cls=BranchKernelError)
    return frozenset(opt_set - elim_set)


def selected_option_live(
    options: Iterable[str],
    selected: str | None,
    eliminated: Iterable[str],
) -> bool:
    """Row-local live-option resolution facet of `disj` (distinct from `addr` argmax)."""

    if selected is None:
        return False
    return str(selected) in live_options(options, eliminated)


def branch_cardinality_bucket(branches: Iterable[str]) -> str:
    n = len({str(x) for x in branches})
    return "zero" if n == 0 else ("one" if n == 1 else "many")


def finite_sat(
    variables: Sequence[str],
    domain: Sequence[T],
    constraint: Callable[[Mapping[str, T]], bool],
    *,
    modality: str = "feasible",
    query: Callable[[Mapping[str, T]], bool] | None = None,
) -> bool | int:
    """`sat`: Exact finite-model satisfaction over `variables -> domain`."""

    vars_tuple = tuple(variables)
    dom_tuple = tuple(domain)
    if not vars_tuple or not dom_tuple:
        raise EpochIKernelError("finite_sat requires non-empty variables and domain")
    if any(not isinstance(v, str) or not v for v in vars_tuple):
        raise EpochIKernelError("finite_sat variable names must be non-empty strings")
    if len(set(vars_tuple)) != len(vars_tuple):
        raise EpochIKernelError("finite_sat requires distinct variable names")
    if len(set(dom_tuple)) != len(dom_tuple) or len({(type(x), x) for x in dom_tuple}) != len(dom_tuple):
        raise EpochIKernelError("finite_sat requires distinct domain elements")
    feasible_models: list[dict[str, T]] = []
    for combo in product(dom_tuple, repeat=len(vars_tuple)):
        assignment = dict(zip(vars_tuple, combo))
        if constraint(assignment):
            feasible_models.append(assignment)

    if modality == "feasible":
        return len(feasible_models) > 0
    if modality == "count":
        if query is None:
            return len(feasible_models)
        return sum(1 for m in feasible_models if query(m))
    if query is None:
        raise EpochIKernelError(f"Modality {modality!r} requires a query predicate")
    if modality == "may":
        return any(query(m) for m in feasible_models)
    if modality == "must":
        return bool(feasible_models) and all(query(m) for m in feasible_models)
    raise EpochIKernelError(f"Unknown sat modality {modality!r}")


def _unique_strings(items: Iterable[str], *, field: str) -> tuple[str, ...]:
    out = tuple(str(x) for x in items)
    if len(set(out)) != len(out):
        raise ConstraintKernelError(f"{field} contains duplicates")
    return out


def _require_universe_member(val: str, universe: set[str], *, field: str) -> None:
    if val not in universe:
        raise ConstraintKernelError(f"{field} outside closed finite universe: {val!r}")


def schedule_feasible_assignments(
    items: Iterable[str],
    slots: Iterable[str],
    constraints: Iterable[Mapping[str, Any]] = (),
) -> tuple[dict[str, str], ...]:
    """All injective ordered-slot assignments satisfying `fixed_slot`, `not_slot`, `before`,
    `not_adjacent`, and `exact_item_count` constraints."""

    item_tuple = _unique_strings(items, field="items")
    slot_tuple = _unique_strings(slots, field="slots")
    if len(item_tuple) > len(slot_tuple):
        return ()
    item_set, slot_set = set(item_tuple), set(slot_tuple)
    c_tuple = tuple(constraints)

    for c in c_tuple:
        kind = str(c.get("kind", ""))
        if kind in {"fixed_slot", "not_slot"}:
            _require_universe_member(str(c.get("item")), item_set, field="constraint.item")
            _require_universe_member(str(c.get("slot")), slot_set, field="constraint.slot")
        elif kind in {"before", "not_adjacent"}:
            _require_universe_member(str(c.get("left")), item_set, field="constraint.left")
            _require_universe_member(str(c.get("right")), item_set, field="constraint.right")
        elif kind == "exact_item_count":
            val = c.get("value")
            if isinstance(val, bool) or not isinstance(val, int) or val < 0:
                raise ConstraintKernelError("exact_item_count value must be a non-negative integer")
        else:
            raise ConstraintKernelError(f"Unknown schedule constraint kind {kind!r}")

    def _holds(asgn: Mapping[str, str], c: Mapping[str, Any]) -> bool:
        kind = str(c["kind"])
        if kind == "fixed_slot":
            return asgn[str(c["item"])] == str(c["slot"])
        if kind == "not_slot":
            return asgn[str(c["item"])] != str(c["slot"])
        if kind == "before":
            return slot_tuple.index(asgn[str(c["left"])]) < slot_tuple.index(asgn[str(c["right"])])
        if kind == "not_adjacent":
            return abs(slot_tuple.index(asgn[str(c["left"])]) - slot_tuple.index(asgn[str(c["right"])])) != 1
        return len(asgn) == int(c["value"])

    feasible: list[dict[str, str]] = []
    for slot_perm in permutations(slot_tuple, len(item_tuple)):
        asgn = dict(zip(item_tuple, slot_perm))
        if all(_holds(asgn, c) for c in c_tuple):
            feasible.append(asgn)
    return tuple(feasible)


def schedule_satisfies(
    items: Iterable[str],
    slots: Iterable[str],
    constraints: Iterable[Mapping[str, Any]],
    query: Mapping[str, Any],
) -> bool:
    """Evaluate `has_feasible_assignment`, `may_assign`, `must_assign`, or `count_eq`."""

    item_tuple = _unique_strings(items, field="items")
    slot_tuple = _unique_strings(slots, field="slots")
    feasible = schedule_feasible_assignments(item_tuple, slot_tuple, constraints)
    kind = str(query.get("kind", ""))
    if kind == "has_feasible_assignment":
        return bool(feasible)
    if kind in {"may_assign", "must_assign"}:
        item = str(query.get("item"))
        slot = str(query.get("slot"))
        _require_universe_member(item, set(item_tuple), field="query.item")
        _require_universe_member(slot, set(slot_tuple), field="query.slot")
        matches = [m[item] == slot for m in feasible]
        return any(matches) if kind == "may_assign" else (bool(matches) and all(matches))
    if kind == "count_eq":
        val = query.get("value")
        if isinstance(val, bool) or not isinstance(val, int):
            raise ConstraintKernelError("count_eq value must be an integer")
        return len(feasible) == val
    raise ConstraintKernelError(f"Unknown schedule query kind {kind!r}")


def selection_feasible_models(
    universe: Iterable[str],
    constraints: Iterable[Mapping[str, Any]] = (),
) -> tuple[tuple[str, ...], ...]:
    """All finite subset models satisfying `include`, `exclude`, `exact_size`, `selected_before`,
    `selected_adjacent`, and `not_adjacent_selected` constraints."""

    u_tuple = _unique_strings(universe, field="universe")
    u_set = set(u_tuple)
    c_tuple = tuple(constraints)

    for c in c_tuple:
        kind = str(c.get("kind", ""))
        if kind in {"include", "exclude"}:
            _require_universe_member(str(c.get("item")), u_set, field="constraint.item")
        elif kind == "exact_size":
            val = c.get("value")
            if isinstance(val, bool) or not isinstance(val, int) or val < 0:
                raise ConstraintKernelError("exact_size value must be a non-negative integer")
        elif kind in {"selected_before", "selected_adjacent", "not_adjacent_selected"}:
            _require_universe_member(str(c.get("left")), u_set, field="constraint.left")
            _require_universe_member(str(c.get("right")), u_set, field="constraint.right")
        else:
            raise ConstraintKernelError(f"Unknown selection constraint kind {kind!r}")

    def _holds(model: frozenset[str], c: Mapping[str, Any]) -> bool:
        kind = str(c["kind"])
        if kind == "include":
            return str(c["item"]) in model
        if kind == "exclude":
            return str(c["item"]) not in model
        if kind == "exact_size":
            return len(model) == int(c["value"])
        left, right = str(c["left"]), str(c["right"])
        if kind == "selected_before":
            return left in model and right in model and u_tuple.index(left) < u_tuple.index(right)
        if kind == "selected_adjacent":
            return left in model and right in model and abs(u_tuple.index(left) - u_tuple.index(right)) == 1
        return not (left in model and right in model and abs(u_tuple.index(left) - u_tuple.index(right)) == 1)

    feasible: list[tuple[str, ...]] = []
    for size in range(len(u_tuple) + 1):
        for combo in combinations(u_tuple, size):
            model = frozenset(combo)
            if all(_holds(model, c) for c in c_tuple):
                feasible.append(combo)
    return tuple(feasible)


def selection_satisfies(
    universe: Iterable[str],
    constraints: Iterable[Mapping[str, Any]],
    query: Mapping[str, Any],
) -> bool:
    """Evaluate `has_feasible_model`, `may_include`, `must_include`, or `count_eq`."""

    u_tuple = _unique_strings(universe, field="universe")
    feasible = selection_feasible_models(u_tuple, constraints)
    kind = str(query.get("kind", ""))
    if kind == "has_feasible_model":
        return bool(feasible)
    if kind in {"may_include", "must_include"}:
        item = str(query.get("item"))
        _require_universe_member(item, set(u_tuple), field="query.item")
        matches = [item in model for model in feasible]
        return any(matches) if kind == "may_include" else (bool(matches) and all(matches))
    if kind == "count_eq":
        val = query.get("value")
        if isinstance(val, bool) or not isinstance(val, int):
            raise ConstraintKernelError("count_eq value must be an integer")
        return len(feasible) == val
    raise ConstraintKernelError(f"Unknown selection query kind {kind!r}")


def feasible_assignment_cardinality_bucket(count: int) -> str:
    if isinstance(count, bool) or not isinstance(count, int) or count < 0:
        raise ConstraintKernelError("feasible assignment count must be a non-negative integer")
    return "zero" if count == 0 else ("one" if count == 1 else "many")


def scoped_witnesses(
    scope: Iterable[str],
    witnesses: Iterable[str],
    universe: Iterable[str] | None = None,
) -> frozenset[str]:
    """Closed finite-universe scoped witness intersection."""

    s_set = frozenset(str(x) for x in scope)
    w_set = frozenset(str(x) for x in witnesses)
    if universe is not None:
        u_set = frozenset(str(x) for x in universe)
        if (s_set - u_set) or (w_set - u_set):
            raise SetKernelError(
                f"Scope or witnesses outside declared universe: "
                f"scope={sorted(s_set - u_set)!r}, witnesses={sorted(w_set - u_set)!r}"
            )
    return frozenset(s_set & w_set)


def scoped_exists(
    scope: Iterable[T],
    witnesses: Iterable[T],
    universe: Iterable[T] | None = None,
) -> bool:
    """`exists`: True iff `scope` intersects `witnesses` non-emptily (within `universe` if supplied)."""

    s_set = set(scope)
    w_set = set(witnesses)
    if universe is not None:
        u_set = set(universe)
        if (s_set - u_set) or (w_set - u_set):
            raise SetKernelError("Scope or witnesses outside declared universe")
    return bool(s_set & w_set)


def witness_cardinality_bucket(
    scope: Iterable[str],
    witnesses: Iterable[str],
    universe: Iterable[str] | None = None,
) -> str:
    n = len(scoped_witnesses(scope, witnesses, universe))
    return "zero" if n == 0 else ("one" if n == 1 else "many")


# ---------------------------------------------------------------------------
# addr, pol, rho
# ---------------------------------------------------------------------------


def argmax_addr(scores: Mapping[str, object]) -> str:
    """`addr`: Row-local unique argmax address selection over exact rationals."""

    if not scores:
        raise EpochIKernelError("argmax_addr requires at least one candidate slot")
    coerced = {slot: q(val) for slot, val in scores.items()}
    best_val = max(coerced.values())
    winners = [slot for slot, val in coerced.items() if val == best_val]
    if len(winners) != 1:
        raise EpochIKernelError(f"Tie for argmax across slots {winners!r}")
    return winners[0]


def apply_policy(
    closed_atoms: Iterable[Atom], query: Atom, *, mode: str = "closed_binary"
) -> str:
    """`pol`: Output partition convention over a fixed deductive closure (`'closed_binary'` or `'open_ternary'`)."""

    closed = set(closed_atoms)
    pos_hit = query in closed
    neg_hit = negate(query) in closed
    if pos_hit and neg_hit:
        raise EpochIKernelError(f"Inconsistent closure contains both {query!r} and its negation")
    if mode == "closed_binary":
        return "True" if pos_hit else "False"
    if mode == "open_ternary":
        if pos_hit:
            return "True"
        if neg_hit:
            return "False"
        return "Unknown"
    raise EpochIKernelError(f"Unsupported policy partition mode {mode!r}")


def readout_express(geometry_state: T, codebook: Mapping[T, str]) -> str:
    """`rho`: Injective non-computing readout homomorphism from geometry to surface."""

    values = list(codebook.values())
    if len(set(values)) != len(values):
        raise EpochIKernelError("Readout codebook must be injective (distinct surface labels)")
    if geometry_state not in codebook:
        raise EpochIKernelError(f"Geometry state {geometry_state!r} absent from readout codebook")
    return codebook[geometry_state]


# ---------------------------------------------------------------------------
# sup: Dung grounded stage trace, AttackEdit restoration, & W1 == W2 overlap
# ---------------------------------------------------------------------------

IN_LABEL = "in"
OUT_LABEL = "out"
UNDEC_LABEL = "undec"

SUPPORTED = "supported"
UNDERMINED = "undermined"
UNDECIDED = "undecided"

INSERT_ATTACK = "insert_attack"
DELETE_ATTACK = "delete_attack"
MOVE = "MOVE"
HOLD = "HOLD"

_LABEL_TO_SUPPORT = {IN_LABEL: SUPPORTED, OUT_LABEL: UNDERMINED, UNDEC_LABEL: UNDECIDED}


def defeasible_support(
    nodes: Iterable[str],
    base_supported: Iterable[str],
    attacks: Iterable[tuple[str, str]],
) -> dict[str, str]:
    """`sup`: Grounded defeasible status (`'supported'`, `'undermined'`, `'undecided'`)."""

    all_nodes = tuple(dict.fromkeys(nodes))
    node_set = set(all_nodes)
    active = set(base_supported)
    if not active <= node_set:
        raise EpochIKernelError("base_supported must be a subset of nodes")

    attackers_of: dict[str, set[str]] = {n: set() for n in all_nodes}
    for src, dst in attacks:
        if src not in node_set or dst not in node_set:
            raise EpochIKernelError(f"Attack edge ({src!r}, {dst!r}) references unknown node")
        if src in active:
            attackers_of[dst].add(src)

    accepted: set[str] = set()
    defeated: set[str] = set()
    changed = True
    while changed:
        changed = False
        for n in all_nodes:
            if n not in active or n in accepted or n in defeated:
                continue
            if attackers_of[n] <= defeated:
                accepted.add(n)
                changed = True
        for n in all_nodes:
            if n not in active or n in defeated:
                continue
            if attackers_of[n] & accepted:
                defeated.add(n)
                changed = True

    verdict: dict[str, str] = {}
    for n in all_nodes:
        if n in accepted:
            verdict[n] = SUPPORTED
        elif n in defeated:
            verdict[n] = UNDERMINED
        else:
            verdict[n] = UNDECIDED
    return verdict


def support_transition(
    nodes: Iterable[str],
    base_supported: Iterable[str],
    attacks_before: Iterable[tuple[str, str]],
    attacks_after: Iterable[tuple[str, str]],
    claim: str,
) -> tuple[str, str, str]:
    """`SupportTransition` relation for `sup`: returns `(before_state, after_state, 'MOVE'|'HOLD')`."""

    v_before = defeasible_support(nodes, base_supported, attacks_before)
    v_after = defeasible_support(nodes, base_supported, attacks_after)
    if claim not in v_before:
        raise EpochIKernelError(f"Queried claim {claim!r} not in nodes")
    b, a = v_before[claim], v_after[claim]
    return b, a, (MOVE if b != a else HOLD)


@dataclass(frozen=True)
class GroundedStage:
    """One canonical stage of the synchronous Dung characteristic iteration (`S_0 = empty`, `S_{i+1} = D_G(S_i)`)."""

    index: int
    in_arguments: tuple[str, ...]
    out_arguments: tuple[str, ...]
    unresolved_arguments: tuple[str, ...]

    def as_dict(self) -> dict[str, object]:
        return {
            "index": self.index,
            "in": list(self.in_arguments),
            "out": list(self.out_arguments),
            "unresolved": list(self.unresolved_arguments),
        }


@dataclass(frozen=True)
class AttackEdit:
    """Neutral typed fixed-vertex attack-edge edit (`insert_attack` | `delete_attack`) with involutive inverse."""

    operation: str
    source: str
    target: str

    def __post_init__(self) -> None:
        if self.operation not in {INSERT_ATTACK, DELETE_ATTACK}:
            raise EpochIKernelError(
                f"Unsupported attack edit {self.operation!r}; expected {INSERT_ATTACK!r} or {DELETE_ATTACK!r}"
            )

    @property
    def edge(self) -> tuple[str, str]:
        return (self.source, self.target)

    def inverse(self) -> AttackEdit:
        inv_op = DELETE_ATTACK if self.operation == INSERT_ATTACK else INSERT_ATTACK
        return AttackEdit(inv_op, self.source, self.target)

    def as_dict(self) -> dict[str, str]:
        return {"operation": self.operation, "source": self.source, "target": self.target}


def _closed_argument_graph(
    arguments: Iterable[str],
    attacks: Iterable[tuple[str, str]],
) -> tuple[tuple[str, ...], tuple[tuple[str, str], ...]]:
    args = tuple(sorted(set(arguments)))
    if not args:
        raise EpochIKernelError("Argumentation graph must contain at least one argument")
    if any(not isinstance(a, str) or not a for a in args):
        raise EpochIKernelError("Argument identifiers must be non-empty strings")
    arg_set = set(args)
    edges = tuple(sorted(set(tuple(e) for e in attacks)))
    for edge in edges:
        if len(edge) != 2:
            raise EpochIKernelError(f"Attack edge must be a 2-tuple, got {edge!r}")
        src, dst = edge
        if src not in arg_set or dst not in arg_set:
            raise EpochIKernelError(
                f"Attack ({src!r}, {dst!r}) names an argument outside the closed argument set"
            )
    return args, edges


def grounded_trace(
    arguments: Iterable[str],
    attacks: Iterable[tuple[str, str]],
) -> tuple[GroundedStage, ...]:
    """Canonical synchronous least-fixed-point trace (`S_0 = empty`, `S_{i+1} = D_G(S_i)`)."""

    args, edges = _closed_argument_graph(arguments, attacks)
    attackers: dict[str, set[str]] = {a: set() for a in args}
    targets: dict[str, set[str]] = {a: set() for a in args}
    for src, dst in edges:
        attackers[dst].add(src)
        targets[src].add(dst)

    accepted: frozenset[str] = frozenset()
    stages: list[GroundedStage] = []
    idx = 0
    while True:
        rejected = frozenset(dst for src in accepted for dst in targets[src])
        unresolved = frozenset(args) - accepted - rejected
        stages.append(
            GroundedStage(
                index=idx,
                in_arguments=tuple(sorted(accepted)),
                out_arguments=tuple(sorted(rejected)),
                unresolved_arguments=tuple(sorted(unresolved)),
            )
        )
        next_accepted = frozenset(a for a in args if attackers[a] <= rejected)
        if next_accepted == accepted:
            return tuple(stages)
        accepted = next_accepted
        idx += 1


def grounded_labelling(
    arguments: Iterable[str],
    attacks: Iterable[tuple[str, str]],
) -> dict[str, str]:
    """Unique grounded labelling (`'in'`, `'out'`, `'undec'`) of a finite closed attack graph."""

    final = grounded_trace(arguments, attacks)[-1]
    labels = {a: IN_LABEL for a in final.in_arguments}
    labels.update({a: OUT_LABEL for a in final.out_arguments})
    labels.update({a: UNDEC_LABEL for a in final.unresolved_arguments})
    return dict(sorted(labels.items()))


def grounded_support_state(
    arguments: Iterable[str],
    attacks: Iterable[tuple[str, str]],
    claim: str,
) -> str:
    """Read `claim` as `'supported'`, `'undermined'`, or `'undecided'` from `grounded_labelling`."""

    lab = grounded_labelling(arguments, attacks)
    if claim not in lab:
        raise EpochIKernelError(f"Claim {claim!r} is not in the closed argument set")
    return _LABEL_TO_SUPPORT[lab[claim]]


def settling_rank(arguments: Iterable[str], attacks: Iterable[tuple[str, str]]) -> int:
    return grounded_trace(arguments, attacks)[-1].index


def claim_decision_rank(
    arguments: Iterable[str], attacks: Iterable[tuple[str, str]], claim: str
) -> int | None:
    stages = grounded_trace(arguments, attacks)
    all_args = set(stages[0].in_arguments) | set(stages[0].out_arguments) | set(stages[0].unresolved_arguments)
    if claim not in all_args:
        raise EpochIKernelError(f"Claim {claim!r} is not in the closed argument set")
    for stage in stages:
        if claim in stage.in_arguments or claim in stage.out_arguments:
            return stage.index
    return None


def defeat_depth(
    labelling: Mapping[str, str],
    attacks: Iterable[tuple[str, str]],
    claim: str,
) -> int | None:
    """Length of a shortest decisive attack/defense chain ending at `claim` (`None` if `undec`)."""

    if claim not in labelling:
        raise EpochIKernelError(f"Claim {claim!r} missing from labelling")
    if labelling[claim] == UNDEC_LABEL:
        return None
    attackers: dict[str, list[str]] = {}
    for src, dst in attacks:
        attackers.setdefault(dst, []).append(src)

    def _depth(node: str, seen: frozenset[str]) -> float:
        atts = attackers.get(node, [])
        reachable = [a for a in atts if a not in seen]
        if labelling[node] == IN_LABEL:
            if not atts:
                return 0
            decided = [a for a in reachable if labelling[a] == OUT_LABEL]
            return float("inf") if not decided else 1 + min(_depth(a, seen | {node}) for a in decided)
        ins = [a for a in reachable if labelling[a] == IN_LABEL]
        return float("inf") if not ins else 1 + min(_depth(a, seen | {node}) for a in ins)

    res = _depth(claim, frozenset())
    if res == float("inf"):
        raise EpochIKernelError(f"Decided claim {claim!r} has no finite decisive chain")
    return int(res)


def apply_attack_edit(
    arguments: Iterable[str],
    attacks: Iterable[tuple[str, str]],
    edit: AttackEdit,
) -> tuple[tuple[str, str], ...]:
    args, edges = _closed_argument_graph(arguments, attacks)
    if edit.source not in args or edit.target not in args:
        raise EpochIKernelError("AttackEdit endpoints must belong to the closed argument set")
    edge_set = set(edges)
    if edit.operation == INSERT_ATTACK:
        if edit.edge in edge_set:
            raise EpochIKernelError(f"Cannot insert already-present attack {edit.edge!r}")
        edge_set.add(edit.edge)
    else:
        if edit.edge not in edge_set:
            raise EpochIKernelError(f"Cannot delete absent attack {edit.edge!r}")
        edge_set.remove(edit.edge)
    return tuple(sorted(edge_set))


def support_edit_transition(
    arguments: Iterable[str],
    attacks: Iterable[tuple[str, str]],
    claim: str,
    edit: AttackEdit,
) -> dict[str, object]:
    """Recompute complete grounded endpoints across `edit` and emit `MOVE` or `HOLD`."""

    args, base_edges = _closed_argument_graph(arguments, attacks)
    if claim not in args:
        raise EpochIKernelError(f"Claim {claim!r} is not in the closed argument set")
    edited_edges = apply_attack_edit(args, base_edges, edit)
    base_trace = grounded_trace(args, base_edges)
    edited_trace = grounded_trace(args, edited_edges)
    base_lab = grounded_labelling(args, base_edges)
    edited_lab = grounded_labelling(args, edited_edges)
    before = _LABEL_TO_SUPPORT[base_lab[claim]]
    after = _LABEL_TO_SUPPORT[edited_lab[claim]]
    b_depth = defeat_depth(base_lab, base_edges, claim)
    a_depth = defeat_depth(edited_lab, edited_edges, claim)
    return {
        "schema": "qsd_support_transition_v1",
        "arguments": list(args),
        "claim": claim,
        "edit": edit.as_dict(),
        "base": {
            "attacks": [list(e) for e in base_edges],
            "trace": [s.as_dict() for s in base_trace],
            "labelling": base_lab,
            "support_state": before,
            "settling_rank": base_trace[-1].index,
            "claim_decision_rank": claim_decision_rank(args, base_edges, claim),
            "defeat_depth": b_depth,
        },
        "edited": {
            "attacks": [list(e) for e in edited_edges],
            "trace": [s.as_dict() for s in edited_trace],
            "labelling": edited_lab,
            "support_state": after,
            "settling_rank": edited_trace[-1].index,
            "claim_decision_rank": claim_decision_rank(args, edited_edges, claim),
            "defeat_depth": a_depth,
        },
        "relation": MOVE if before != after else HOLD,
        "inverse_edit": edit.inverse().as_dict(),
    }


def restoration_certificate(
    arguments: Iterable[str],
    attacks: Iterable[tuple[str, str]],
    claim: str,
    edit: AttackEdit,
) -> dict[str, object]:
    """Verify exact invertibility of `edit` and `edit.inverse()` across full grounded traces."""

    args, base_edges = _closed_argument_graph(arguments, attacks)
    forward = support_edit_transition(args, base_edges, claim, edit)
    edited_edges = tuple(tuple(e) for e in forward["edited"]["attacks"])  # type: ignore[index]
    reverse = support_edit_transition(args, edited_edges, claim, edit.inverse())
    restored_edges = tuple(tuple(e) for e in reverse["edited"]["attacks"])  # type: ignore[index]
    if restored_edges != base_edges or reverse["edited"] != forward["base"] or reverse["relation"] != forward["relation"]:
        raise EpochIKernelError("Inverse AttackEdit failed exact endpoint restoration")
    return {
        "schema": "qsd_support_restoration_certificate_v1",
        "forward": forward,
        "reverse": reverse,
        "restored": True,
    }


def claim_preserving_edit_signature(
    arguments: Iterable[str],
    attacks: Iterable[tuple[str, str]],
    claim: str,
    edit: AttackEdit,
) -> str:
    """Canonical signature invariant under claim-preserving vertex isomorphism."""

    args, edges = _closed_argument_graph(arguments, attacks)
    if claim not in args:
        raise EpochIKernelError(f"Claim {claim!r} is not in the closed argument set")
    others = tuple(a for a in args if a != claim)
    best: str | None = None
    for ordering in permutations(others):
        rename = {claim: "v0"}
        rename.update({a: f"v{idx}" for idx, a in enumerate(ordering, 1)})
        payload = {
            "arguments": [f"v{idx}" for idx in range(len(args))],
            "claim": "v0",
            "attacks": sorted([rename[s], rename[t]] for s, t in edges),
            "edit": {
                "operation": edit.operation,
                "source": rename[edit.source],
                "target": rename[edit.target],
            },
        }
        encoded = json.dumps(payload, sort_keys=True, separators=(",", ":"))
        if best is None or encoded < best:
            best = encoded
    assert best is not None
    return best


def encode_attack_graph_as_horn_naf(
    arguments: Iterable[str],
    attacks: Iterable[tuple[str, str]],
) -> tuple[tuple[Atom, ...], tuple[Rule, ...], frozenset[str]]:
    """Canonical carrier map encoding a Dung attack graph into a `NAF/stratified` Horn program:

        in(x)       :- arg(x), not defeated(x)
        defeated(y) :- in(x)                    for each attack x -> y
    """

    args, edges = _closed_argument_graph(arguments, attacks)
    facts = tuple(Atom("arg", (a,)) for a in args)
    rules: list[Rule] = [
        Rule((Atom("arg", (a,)), Atom("defeated", (a,), negated=True)), Atom("in", (a,)))
        for a in args
    ]
    rules.extend(Rule((Atom("in", (src,)),), Atom("defeated", (dst,))) for src, dst in edges)
    return facts, tuple(rules), frozenset(args)


@dataclass(frozen=True)
class W1W2OverlapVerdict:
    """Result of comparing `W1` (`NAF/stratified`) and `W2` (`grounded`) on an attack graph."""

    w2_support_state: str
    w1_stratifiable: bool
    w1_support_state: str | None
    overlap_agrees: bool


def verify_w1_w2_overlap(
    arguments: Iterable[str],
    attacks: Iterable[tuple[str, str]],
    claim: str,
) -> W1W2OverlapVerdict:
    """Verify the `W1 == W2` overlap theorem on `(arguments, attacks, claim)`.

    - On locally stratifiable (acyclic) attack graphs, `W1` (`query_stratified`) and `W2`
      (`grounded_support_state`) agree identically (`overlap_agrees == True`).
    - On cyclic attack graphs, `W1` raises `NonStratifiableError` (`w1_stratifiable == False`),
      while `W2` evaluates the unique grounded fixed point (`supported`, `undermined`, or `undecided`).
    """

    w2 = grounded_support_state(arguments, attacks, claim)
    facts, rules, ents = encode_attack_graph_as_horn_naf(arguments, attacks)
    try:
        in_lbl = query_stratified(facts, rules, Atom("in", (claim,)), entities=ents, mode="open_ternary")
        def_lbl = query_stratified(facts, rules, Atom("defeated", (claim,)), entities=ents, mode="open_ternary")
    except NonStratifiableError:
        return W1W2OverlapVerdict(
            w2_support_state=w2,
            w1_stratifiable=False,
            w1_support_state=None,
            overlap_agrees=True,
        )
    w1 = SUPPORTED if in_lbl == "True" else (UNDERMINED if def_lbl == "True" else UNDECIDED)
    return W1W2OverlapVerdict(
        w2_support_state=w2,
        w1_stratifiable=True,
        w1_support_state=w1,
        overlap_agrees=(w1 == w2),
    )


# ---------------------------------------------------------------------------
# 16. Specificity Defeat (`S_1 > S_2`), Modus Tollens / Case-Split,
#     Quantifier Alternation, & Ground Equational Congruence
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class ProofNode:
    """Typed derivation tree recording exact antecedent-footprint provenance."""

    conclusion: Atom
    children: tuple[ProofNode, ...] = ()
    rule: Rule | None = None

    def support_footprint(self) -> frozenset[Atom]:
        if not self.children:
            return frozenset({self.conclusion})
        acc: set[Atom] = {c.conclusion for c in self.children}
        for child in self.children:
            acc.update(child.support_footprint())
        return frozenset(acc)


def specificity_override_query(
    facts: Iterable[Atom],
    rules: Iterable[Rule],
    query: Atom,
    mode: str = "open_ternary",
) -> tuple[str, tuple[frozenset[Atom], ...]]:
    """Evaluate competing signed ground Horn derivations under strict antecedent-footprint
    specificity dominance (`S_1 > S_2`, `sup` Witness 3).

    A derivation `d_1` overrides an opposing-polarity derivation `d_2` for the same unsigned
    atom iff `d_1.support_footprint() > d_2.support_footprint()` (strict superset). When no
    opposing derivations exist, this coincides with monotone Horn closure."""

    fact_list = tuple(facts)
    rule_list = tuple(rules)
    for r in rule_list:
        if any(a.free_vars() for a in (*r.premises, r.conclusion)):
            raise EpochIKernelError("specificity_override_query expects ground rules")

    trees_by_atom: dict[Atom, list[ProofNode]] = {}
    seen_footprints: set[tuple[Atom, frozenset[Atom]]] = set()
    for f in fact_list:
        node = ProofNode(conclusion=f)
        key = (f, node.support_footprint())
        if key not in seen_footprints:
            seen_footprints.add(key)
            trees_by_atom.setdefault(f, []).append(node)

    changed = True
    while changed:
        changed = False
        for r in rule_list:
            prem_lists = [trees_by_atom.get(p, []) for p in r.premises]
            if any(len(pl) == 0 for pl in prem_lists):
                continue
            from itertools import product as _prod

            for combo in _prod(*prem_lists):
                if any(r.conclusion == c.conclusion for c in combo):
                    continue
                node = ProofNode(conclusion=r.conclusion, children=tuple(combo), rule=r)
                fp = node.support_footprint()
                key = (r.conclusion, fp)
                if key not in seen_footprints:
                    seen_footprints.add(key)
                    trees_by_atom.setdefault(r.conclusion, []).append(node)
                    changed = True

    pos_atom = query.with_negation(False)
    neg_atom = query.with_negation(True)
    pos_fps = {n.support_footprint() for n in trees_by_atom.get(pos_atom, ())}
    neg_fps = {n.support_footprint() for n in trees_by_atom.get(neg_atom, ())}

    surviving_pos = tuple(
        sorted(
            (fp for fp in pos_fps if not any(nfp > fp for nfp in neg_fps)),
            key=lambda s: tuple(sorted(str(x) for x in s)),
        )
    )
    surviving_neg = tuple(
        sorted(
            (fp for fp in neg_fps if not any(pfp > fp for pfp in pos_fps)),
            key=lambda s: tuple(sorted(str(x) for x in s)),
        )
    )

    pos_hit = len(surviving_pos) > 0
    neg_hit = len(surviving_neg) > 0
    if pos_hit and neg_hit:
        raise ContradictionError(
            f"Unresolved specificity tie between positive {surviving_pos} and negative {surviving_neg}"
        )
    closed_surviving: set[Atom] = set()
    if pos_hit:
        closed_surviving.add(pos_atom)
    if neg_hit:
        closed_surviving.add(neg_atom)
    lbl = apply_policy(closed_surviving, query, mode=mode)
    winners = surviving_pos if pos_hit else surviving_neg
    return lbl, winners


def classical_clause_consequence(
    facts: Iterable[tuple[str, bool]],
    implications: Iterable[tuple[tuple[str, bool], tuple[str, bool]]],
    disjunctions: Iterable[tuple[tuple[str, bool], tuple[str, bool]]],
    query: tuple[str, bool],
    mode: str = "open_ternary",
) -> tuple[str, tuple[str, ...]]:
    """Decide signed-literal consequence under forward Horn rules, classical contrapositive
    (`Modus Tollens`: `(P -> Q) & ~Q |- ~P`), and binary disjunctive case-splitting
    (`(A | B) & (A -> C) & (B -> C) |- C`), returning `(label, trace)`."""

    known: set[tuple[str, bool]] = {(str(v), bool(p)) for v, p in facts}
    imps = [((str(p[0]), bool(p[1])), (str(q[0]), bool(q[1]))) for p, q in implications]
    disjs = [((str(a[0]), bool(a[1])), (str(b[0]), bool(b[1]))) for a, b in disjunctions]
    trace: list[str] = []

    def _neg(lit: tuple[str, bool]) -> tuple[str, bool]:
        return (lit[0], not lit[1])

    def _close_direct_and_mt(seed: set[tuple[str, bool]], rec_trace: list[str] | None = None) -> set[tuple[str, bool]]:
        cur = set(seed)
        progressed = True
        while progressed:
            progressed = False
            for p, q in imps:
                if p in cur and q not in cur:
                    cur.add(q)
                    if rec_trace is not None:
                        rec_trace.append(f"MP:{p}->{q}")
                    progressed = True
                if _neg(q) in cur and _neg(p) not in cur:
                    cur.add(_neg(p))
                    if rec_trace is not None:
                        rec_trace.append(f"MT:~{q}->~{p}")
                    progressed = True
            for a, b in disjs:
                if _neg(a) in cur and b not in cur:
                    cur.add(b)
                    if rec_trace is not None:
                        rec_trace.append(f"UnitRes:~{a}=>{b}")
                    progressed = True
                if _neg(b) in cur and a not in cur:
                    cur.add(a)
                    if rec_trace is not None:
                        rec_trace.append(f"UnitRes:~{b}=>{a}")
                    progressed = True
        return cur

    known = _close_direct_and_mt(known, trace)
    progressed = True
    while progressed:
        progressed = False
        for a, b in disjs:
            branch_a = _close_direct_and_mt(known | {a})
            branch_b = _close_direct_and_mt(known | {b})
            shared = (branch_a & branch_b) - known
            if shared:
                for lit in sorted(shared):
                    known.add(lit)
                    trace.append(f"CaseSplit:({a}|{b})=>{lit}")
                known = _close_direct_and_mt(known, trace)
                progressed = True

    for v, p in list(known):
        if (v, not p) in known:
            raise ContradictionError(f"Classical contradiction on variable {v!r}")

    q_lit = (str(query[0]), bool(query[1]))
    q_atom = Atom(q_lit[0], (), negated=not q_lit[1])
    closed_atoms = {Atom(v, (), negated=not p) for v, p in known}
    lbl = apply_policy(closed_atoms, q_atom, mode=mode)
    return lbl, tuple(trace)


def evaluate_quantifier_alternation(
    domain: Iterable[str],
    relation: Iterable[tuple[str, str]],
    pattern: str,
) -> tuple[bool, dict[str, Any]]:
    """Evaluate nested finite-domain quantifier alternation (`'forall_exists'` vs.
    `'exists_forall'`) with explicit Skolem / counterexample certificates."""

    dom = tuple(dict.fromkeys(str(x) for x in domain))
    if not dom:
        raise EpochIKernelError("Quantifier domain must be non-empty")
    rel = {(str(x), str(y)) for x, y in relation if str(x) in dom and str(y) in dom}

    if pattern == "forall_exists":
        skolem: dict[str, str] = {}
        for x in dom:
            witness = next((y for y in dom if (x, y) in rel), None)
            if witness is None:
                return False, {"pattern": pattern, "counterexample_x": x}
            skolem[x] = witness
        return True, {"pattern": pattern, "skolem_witness": skolem}
    if pattern == "exists_forall":
        for y in dom:
            if all((x, y) in rel for x in dom):
                return True, {"pattern": pattern, "universal_witness_y": y}
        counter_skolem = {y: next(x for x in dom if (x, y) not in rel) for y in dom}
        return False, {"pattern": pattern, "counter_skolem_x_per_y": counter_skolem}
    raise EpochIKernelError(f"Unsupported quantifier pattern {pattern!r}")


def ground_equational_congruence(
    equations: Iterable[tuple[Any, Any]],
    lhs_term: Any,
    rhs_term: Any,
) -> bool:
    """Decide Birkhoff ground equational congruence `equations |- lhs_term == rhs_term`
    over nested ground tuples `(sym, arg_1, ..., arg_k)` and atomic constants."""

    def _norm_term(t: Any) -> Any:
        if isinstance(t, str):
            return t
        if isinstance(t, tuple) and len(t) >= 2 and isinstance(t[0], str):
            return (t[0], *(_norm_term(sub) for sub in t[1:]))
        raise EpochIKernelError(f"Invalid ground term {t!r}")

    eq_list = [(_norm_term(l), _norm_term(r)) for l, r in equations]
    lhs = _norm_term(lhs_term)
    rhs = _norm_term(rhs_term)

    subterms: set[Any] = set()

    def _collect(t: Any) -> None:
        subterms.add(t)
        if isinstance(t, tuple):
            for s in t[1:]:
                _collect(s)

    for l, r in eq_list:
        _collect(l)
        _collect(r)
    _collect(lhs)
    _collect(rhs)

    parent: dict[Any, Any] = {t: t for t in subterms}

    def _find(t: Any) -> Any:
        while parent[t] != t:
            parent[t] = parent[parent[t]]
            t = parent[t]
        return t

    def _union(a: Any, b: Any) -> bool:
        ra, rb = _find(a), _find(b)
        if ra == rb:
            return False
        parent[rb] = ra
        return True

    for l, r in eq_list:
        _union(l, r)

    app_terms = [t for t in subterms if isinstance(t, tuple)]
    changed = True
    while changed:
        changed = False
        for i, t1 in enumerate(app_terms):
            for t2 in app_terms[i + 1 :]:
                if t1[0] == t2[0] and len(t1) == len(t2):
                    if all(_find(a) == _find(b) for a, b in zip(t1[1:], t2[1:])):
                        if _union(t1, t2):
                            changed = True
    return _find(lhs) == _find(rhs)
