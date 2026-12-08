# Copyright (c) 2025-2026 Sophontic Inc. (Julian D. Michels).
# Licensed under the BSD 3-Clause License with Explicit Patent Reservation (no patent license granted); see ../LICENSE.

"""Executable Exact Extension Calculus & Law-Derived Operator Dependency Lattice.

Provides the finite executable Python mirror of `lean/QSD/ExtensionCalculus.lean` together
with the programmatic derivation of the QSD operator dependency lattice (`docs/OPERATOR_LATTICE.md`):

1. **Semantic Dependency Posets vs. Presentations (`DependencyPoset`):**
   - Verifies strict rank certificates (`ExtensionCalculusError` on cyclic dependencies);
   - Separates semantic order (`(components_set, lt_pairs)`) from presentation coordinates
     (enumeration order, duplicate entries, rank shifts, redundant transitive edges);
   - Constructs down-closed `BuildDomain` sets and derives antichain `Frontier` objects.
2. **Contravariant Realization Presheaves & Extension Fibers (`RealizationPresheaf`):**
   - Computes `extension_fiber(A, B, x)` and proved emptiness `is_obstructed(A, B, x)`;
   - Verifies **Theorem A** (`iterated_witness_bijection`) and `verify_order_independence`;
   - Verifies unconditional **Sibling Exchange** (`sibling_exchange_bijection`);
   - Verifies **Theorem T3** (`frontier_product_bijection`) under locality stability;
   - Reproduces both formal falsifiers (`conflict_falsifier_witness` for cross-level
     obstruction and `sibling_transport_falsifier_witness` for sibling cross-support).
3. **Two-Grain Operator & Facet Dependency Posets (`derive_operator_lattice`, `derive_facet_dependency_graph`):**
   - `derive_operator_lattice()` validates the explicit coarse whole-operator extension-round
     presentation (`LATTICE_NODES`, `LATTICE_EDGES`, `LATTICE_ANTICHAINS`), where whole Epoch-II
     operators form `epoch_ii_parallel` because each possesses at least one standalone base facet
     over its carrier;
   - `derive_facet_dependency_graph()` programmatically extracts the fine `(operator, carrier, facet)`
     dependency poset across all `53` claim-bearing `KernelEntry` rows directly from the live AST
     call graph of registered `(oracle, teacher)` functions and the context-conditioned
     `CONTRAST_FIBER_DISPOSITION_RULES` in `qsd/cells.py` (recovering e.g. `quad < cgr` on
     `covariance_clumping_q` and `cpl < saddle` on `desirability/linear_bellman_q`).
"""

from __future__ import annotations

import ast
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Iterable, Mapping, Sequence


class ExtensionCalculusError(ValueError):
    """Raised when a dependency graph, build domain, frontier, or presheaf violates its laws."""


@dataclass(frozen=True)
class DependencyPoset:
    """Finite strict dependency poset separating semantic relation from presentation data."""

    components: tuple[str, ...]
    direct_deps: Mapping[str, tuple[str, ...]]
    rank: Mapping[str, int]
    lt_pairs: frozenset[tuple[str, str]]

    @classmethod
    def from_presentation(
        cls,
        components: Iterable[str],
        deps: Mapping[str, Iterable[str]],
        rank: Mapping[str, int] | None = None,
    ) -> DependencyPoset:
        raw_list = [str(c) for c in components]
        if not raw_list:
            raise ExtensionCalculusError("DependencyPoset requires at least one component")
        comp_set = set(raw_list)
        canonical_comps = tuple(dict.fromkeys(raw_list))

        clean_deps: dict[str, tuple[str, ...]] = {}
        for c in canonical_comps:
            d_list = tuple(str(d) for d in deps.get(c, ()))
            unknown = set(d_list) - comp_set
            if unknown:
                raise ExtensionCalculusError(
                    f"Component {c!r} declares unknown prerequisites {sorted(unknown)!r}"
                )
            clean_deps[c] = d_list

        # Compute transitive chains: (d, c) in lt_pairs iff d is a prerequisite of c (d < c)
        lt: set[tuple[str, str]] = set()
        for c, ds in clean_deps.items():
            for d in ds:
                lt.add((d, c))
        changed = True
        while changed:
            changed = False
            for a, b in list(lt):
                for c, d in list(lt):
                    if b == c and (a, d) not in lt:
                        lt.add((a, d))
                        changed = True

        for c in canonical_comps:
            if (c, c) in lt:
                raise ExtensionCalculusError(
                    f"Cyclic dependency detected through {c!r}: no strict rank certificate exists"
                )

        if rank is not None:
            clean_rank = {str(k): int(v) for k, v in rank.items()}
            if set(clean_rank) != comp_set:
                raise ExtensionCalculusError("Supplied rank map must cover all components")
            for c, ds in clean_deps.items():
                for d in ds:
                    if not (clean_rank[d] < clean_rank[c]):
                        raise ExtensionCalculusError(
                            f"Invalid rank certificate on edge {d!r} -> {c!r}: "
                            f"rank[{d!r}]={clean_rank[d]} >= rank[{c!r}]={clean_rank[c]}"
                        )
        else:
            # Canonical topological depth rank
            clean_rank = {c: 0 for c in canonical_comps}
            progressed = True
            while progressed:
                progressed = False
                for c, ds in clean_deps.items():
                    for d in ds:
                        if clean_rank[c] <= clean_rank[d]:
                            clean_rank[c] = clean_rank[d] + 1
                            progressed = True

        return cls(
            components=canonical_comps,
            direct_deps=clean_deps,
            rank=clean_rank,
            lt_pairs=frozenset(lt),
        )

    def lt(self, d: str, c: str) -> bool:
        """True iff `d` is a strict semantic prerequisite of `c` (`d < c`)."""

        return (d, c) in self.lt_pairs

    def incomparable(self, a: str, b: str) -> bool:
        return a != b and not self.lt(a, b) and not self.lt(b, a)

    def semantic_signature(self) -> tuple[frozenset[str], frozenset[tuple[str, str]]]:
        """Presentation-free semantic identity `(ComponentSet, LtRelation)`."""

        return (frozenset(self.components), self.lt_pairs)

    def empty_domain(self) -> frozenset[str]:
        return frozenset()

    def total_domain(self) -> frozenset[str]:
        return frozenset(self.components)

    def domain(self, members: Iterable[str]) -> frozenset[str]:
        """Validate and return an extensional down-closed `BuildDomain`."""

        mem = frozenset(str(x) for x in members)
        unknown = mem - set(self.components)
        if unknown:
            raise ExtensionCalculusError(f"Domain contains unknown components {sorted(unknown)!r}")
        for c in mem:
            for d in self.components:
                if self.lt(d, c) and d not in mem:
                    raise ExtensionCalculusError(
                        f"Set {sorted(mem)!r} is not down-closed: {c!r} requires missing {d!r}"
                    )
        return mem

    def attachable(self, domain: frozenset[str], c: str) -> bool:
        """True iff `c` is absent from `domain` and all semantic prerequisites `d < c` lie in `domain`."""

        self.domain(domain)
        if c not in self.components or c in domain:
            return False
        return all(d in domain for d in self.components if self.lt(d, c))

    def insert(self, domain: frozenset[str], c: str) -> frozenset[str]:
        """Insert boundary-ready component `c` into `domain` (`boundary` present; `c` may already be present for general walks)."""

        self.domain(domain)
        if c not in self.components:
            raise ExtensionCalculusError(f"Unknown component {c!r}")
        missing = [d for d in self.components if self.lt(d, c) and d not in domain]
        if missing:
            raise ExtensionCalculusError(
                f"Cannot insert {c!r} over {sorted(domain)!r}: missing prerequisites {missing!r}"
            )
        return domain | {c}

    def frontier(self, domain: frozenset[str], candidates: Sequence[str] | None = None) -> tuple[str, ...]:
        """Construct a verified duplicate-free `Frontier` over `domain` (automatically an antichain)."""

        self.domain(domain)
        if candidates is None:
            front = tuple(c for c in self.components if self.attachable(domain, c))
        else:
            front = tuple(str(c) for c in candidates)
            if len(set(front)) != len(front):
                raise ExtensionCalculusError(f"Frontier {front!r} contains duplicates (violates nodup)")
            for c in front:
                if not self.attachable(domain, c):
                    raise ExtensionCalculusError(
                        f"Component {c!r} is not attachable over domain {sorted(domain)!r}"
                    )
        # Derived antichain check (Lemma 3.1 / Frontier.antichain)
        for a in front:
            for b in front:
                if self.lt(a, b):
                    raise AssertionError("Impossible: attachable components must form an antichain")
        return front

    def insert_all(self, domain: frozenset[str], frontier_components: Sequence[str]) -> frozenset[str]:
        cur = self.domain(domain)
        for c in frontier_components:
            if not all(d in cur for d in self.components if self.lt(d, c)):
                raise ExtensionCalculusError(f"Component {c!r} boundary not satisfied during insert_all")
            cur = cur | {c}
        return cur


def verify_coordinate_invariance(
    poset: DependencyPoset,
    alt_components: Iterable[str],
    alt_deps: Mapping[str, Iterable[str]],
    alt_rank: Mapping[str, int] | None = None,
) -> bool:
    """Verify that an alternative valid presentation generates the exact same semantic category."""

    alt = DependencyPoset.from_presentation(alt_components, alt_deps, alt_rank)
    return poset.semantic_signature() == alt.semantic_signature()


Realization = tuple[tuple[str, Any], ...]


def make_realization(mapping: Mapping[str, Any]) -> Realization:
    return tuple(sorted((str(k), v) for k, v in mapping.items()))


@dataclass(frozen=True)
class RealizationPresheaf:
    """Contravariant presheaf of finite realizations over `DependencyPoset` build domains."""

    poset: DependencyPoset
    carrier_of: Callable[[frozenset[str]], tuple[Realization, ...]]

    def restrict(self, sub_domain: frozenset[str], sup_domain: frozenset[str], x: Realization) -> Realization:
        if not (sub_domain <= sup_domain):
            raise ExtensionCalculusError("restrict requires sub_domain <= sup_domain")
        return tuple((k, v) for k, v in x if k in sub_domain)

    def extension_fiber(
        self,
        sub_domain: frozenset[str],
        sup_domain: frozenset[str],
        x: Realization,
    ) -> tuple[Realization, ...]:
        """`ExtensionFiber R (A <= B) x`: all `y in R(B)` restricting to `x` on `A`."""

        self.poset.domain(sub_domain)
        self.poset.domain(sup_domain)
        if not (sub_domain <= sup_domain):
            raise ExtensionCalculusError("extension_fiber requires sub_domain <= sup_domain")
        return tuple(
            y for y in self.carrier_of(sup_domain)
            if self.restrict(sub_domain, sup_domain, y) == x
        )

    def is_obstructed(
        self,
        sub_domain: frozenset[str],
        sup_domain: frozenset[str],
        x: Realization,
    ) -> bool:
        return len(self.extension_fiber(sub_domain, sup_domain, x)) == 0

    def iterated_witnesses(
        self,
        base_domain: frozenset[str],
        walk: Sequence[str],
        x: Realization,
    ) -> tuple[tuple[Realization, ...], ...]:
        """Compute all iterated dependent-sum witness chains along `walk` (Theorem A RHS)."""

        if not walk:
            return ((),)
        head, tail = walk[0], walk[1:]
        next_dom = self.poset.insert(base_domain, head)
        out: list[tuple[Realization, ...]] = []
        for e in self.extension_fiber(base_domain, next_dom, x):
            for rest in self.iterated_witnesses(next_dom, tail, e):
                out.append((e, *rest))
        return tuple(out)

    def verify_theorem_a(
        self,
        base_domain: frozenset[str],
        walk: Sequence[str],
        x: Realization,
    ) -> bool:
        """Verify constructive bijection between `ExtensionFiber(A <= B, x)` and `IteratedWitness(walk, x)`."""

        domains: list[frozenset[str]] = [self.poset.domain(base_domain)]
        for c in walk:
            domains.append(self.poset.insert(domains[-1], c))
        target_dom = domains[-1]
        composite_fiber = self.extension_fiber(domains[0], target_dom, x)
        iterated = self.iterated_witnesses(domains[0], walk, x)

        def _to_fun(z: Realization) -> tuple[Realization, ...]:
            return tuple(self.restrict(d, target_dom, z) for d in domains[1:])

        def _inv_fun(chain: tuple[Realization, ...]) -> Realization:
            return chain[-1] if chain else x

        iterated_set = set(iterated)
        composite_set = set(composite_fiber)
        if len(composite_set) != len(composite_fiber) or len(iterated_set) != len(iterated):
            return False
        return (
            all(_to_fun(z) in iterated_set and _inv_fun(_to_fun(z)) == z for z in composite_fiber)
            and all(_inv_fun(w) in composite_set and _to_fun(_inv_fun(w)) == w for w in iterated)
        )

    def verify_sibling_exchange(
        self,
        base_domain: frozenset[str],
        c1: str,
        c2: str,
        x: Realization,
    ) -> bool:
        """Verify unconditional sibling exchange `Iterated([c1, c2]) ~= Iterated([c2, c1])`."""

        w12 = self.iterated_witnesses(base_domain, (c1, c2), x)
        w21 = self.iterated_witnesses(base_domain, (c2, c1), x)
        finals_12 = {chain[-1] for chain in w12}
        finals_21 = {chain[-1] for chain in w21}
        return len(w12) == len(w21) and finals_12 == finals_21

    def verify_frontier_factorization(
        self,
        base_domain: frozenset[str],
        frontier: Sequence[str],
        x: Realization,
    ) -> bool:
        """Check whether `ExtensionFiber(A <= A U F, x)` bijects with `Prod_{c in F} ExtensionFiber(A <= A U {c}, x)`."""

        verified_f = self.poset.frontier(base_domain, frontier)
        target_dom = self.poset.insert_all(base_domain, verified_f)
        composite = self.extension_fiber(base_domain, target_dom, x)

        factors: list[tuple[Realization, ...]] = [
            self.extension_fiber(base_domain, self.poset.insert(base_domain, c), x)
            for c in verified_f
        ]
        prod_count = 1
        for fac in factors:
            prod_count *= len(fac)
        if len(composite) != prod_count:
            return False

        projected = {
            tuple(self.restrict(self.poset.insert(base_domain, c), target_dom, z) for c in verified_f)
            for z in composite
        }
        return len(projected) == prod_count


def conflict_falsifier_witness() -> dict[str, Any]:
    """Executable Non-Theorem 3.4 witness (`conflictFamily` in `ExtensionCalculus.lean`):
    branches `[c1, c2]` and `[c1, c3]` are each inhabited over `empty`, while `total` is obstructed."""

    poset = DependencyPoset.from_presentation(
        ("c1", "c2", "c3"),
        {"c1": (), "c2": ("c1",), "c3": ("c1",)},
    )

    def _carrier(dom: frozenset[str]) -> tuple[Realization, ...]:
        elems = sorted(dom)
        out: list[Realization] = []
        n = len(elems)
        for mask in range(1 << n):
            assign = {elems[i]: bool((mask >> i) & 1) for i in range(n)}
            if "c2" in dom and "c1" in dom and assign["c1"] is not True:
                continue
            if "c3" in dom and "c1" in dom and assign["c1"] is not False:
                continue
            out.append(make_realization(assign))
        return tuple(out)

    presheaf = RealizationPresheaf(poset=poset, carrier_of=_carrier)
    empty = poset.empty_domain()
    base = make_realization({})
    dom12 = poset.insert_all(empty, ("c1", "c2"))
    dom13 = poset.insert_all(empty, ("c1", "c3"))
    total = poset.total_domain()
    return {
        "branch_12_count": len(presheaf.extension_fiber(empty, dom12, base)),
        "branch_13_count": len(presheaf.extension_fiber(empty, dom13, base)),
        "total_obstructed": presheaf.is_obstructed(empty, total, base),
    }


def sibling_transport_falsifier_witness() -> dict[str, Any]:
    """Executable T3 falsifier (`sibFamily` in `ExtensionCalculus.lean`):
    siblings `s1, s2` with cross-support `f(s1) == f(s2)` when both present have base fiber
    cardinalities `(2, 2)` (`2 * 2 = 4`) while composite fiber cardinality is `2` (no transport)."""

    poset = DependencyPoset.from_presentation(("s1", "s2"), {"s1": (), "s2": ()})

    def _carrier(dom: frozenset[str]) -> tuple[Realization, ...]:
        elems = sorted(dom)
        out: list[Realization] = []
        n = len(elems)
        for mask in range(1 << n):
            assign = {elems[i]: bool((mask >> i) & 1) for i in range(n)}
            if "s1" in dom and "s2" in dom and assign["s1"] != assign["s2"]:
                continue
            out.append(make_realization(assign))
        return tuple(out)

    presheaf = RealizationPresheaf(poset=poset, carrier_of=_carrier)
    empty = poset.empty_domain()
    base = make_realization({})
    f_s2_base = presheaf.extension_fiber(empty, poset.insert(empty, "s2"), base)
    e1_true = make_realization({"s1": True})
    f_s2_post = presheaf.extension_fiber(poset.insert(empty, "s1"), poset.total_domain(), e1_true)
    return {
        "base_s2_fiber_size": len(f_s2_base),
        "post_s1_s2_fiber_size": len(f_s2_post),
        "exchange_still_holds": presheaf.verify_sibling_exchange(empty, "s1", "s2", base),
        "frontier_factorizes": presheaf.verify_frontier_factorization(empty, ("s1", "s2"), base),
    }


# ---------------------------------------------------------------------------
# Law-Derived Operator Dependency Lattice (`docs/OPERATOR_LATTICE.md`)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class LatticeNode:
    node_id: str
    round_band: str
    operators: tuple[str, ...]
    law_basis: str


@dataclass(frozen=True)
class LatticeEdge:
    source: str
    target: str
    relation: str  # "strict_precedence" (<) or "coemergence" (≍)
    law_citation: str


@dataclass(frozen=True)
class OperatorLattice:
    nodes: tuple[LatticeNode, ...]
    edges: tuple[LatticeEdge, ...]
    poset: DependencyPoset
    antichains: Mapping[str, tuple[str, ...]]


LATTICE_NODES: tuple[LatticeNode, ...] = (
    LatticeNode("carrier", "L0", (), "Typed carrier sorts (sorts.json value_type)"),
    LatticeNode("match", "L0", ("match",), "Atom & polarity equivalence"),
    LatticeNode("cl1", "L0", ("Cl",), "Single-step modus ponens application"),
    LatticeNode("cl_star", "L1", ("Cl", "neg"), "Iterated deductive closure co-emergent with polarity propagation"),
    LatticeNode("addr", "L1", ("addr",), "Row-local argmax over match comparison scores"),
    LatticeNode("composition", "L1", ("Cl",), "Binary relational / ordering edge composition"),
    LatticeNode("compare", "L1_adjacent", ("compare",), "Strict-order and exact rational threshold order_relation"),
    LatticeNode("disj", "L1_adjacent", ("disj",), "Closed finite-branch disjunction and live-option resolution"),
    LatticeNode("sat", "L1_adjacent", ("sat",), "Closed finite assignment and subset constraint satisfaction"),
    LatticeNode("exists", "L1_adjacent", ("exists",), "Scoped finite-set witness intersection"),
    LatticeNode("cpl", "L1_adjacent", ("cpl",), "Reader-writer bilinear coupling, gauge twins, and chiral rings"),
    LatticeNode("comm", "L1_adjacent", ("comm",), "Operator Lie brackets, group holonomy, and loop resolvents"),
    LatticeNode("transduce", "L1_adjacent", ("transduce",), "Pre-paid rational cone frame-safe state transduction"),
    LatticeNode("flux", "L1_adjacent", ("flux",), "Kirchhoff-Hodge path-current decomposition"),
    LatticeNode("quad", "L1_adjacent", ("quad",), "Sym^2 midpoint Hessian homophily energy"),
    LatticeNode("saddle", "L1_adjacent", ("saddle",), "Minimax duality, Todorov desirability, and Borromean guarded OR"),
    LatticeNode("cgr", "L1_adjacent", ("cgr",), "Coarse-graining intertwiner defect split and multiscale telescoping"),
    LatticeNode("pol", "L2", ("pol",), "Output label partition convention over fixed Cl closure"),
    LatticeNode("nf", "L2", ("nf",), "Idempotent equivalence quotient over composition paths"),
    LatticeNode("inv", "L2", ("inv",), "Orientation involution and anti-automorphism of composition"),
    LatticeNode("pi", "L2", ("pi",), "Idempotent coordinate / register projection"),
    LatticeNode("rho", "L2", ("rho",), "Injective non-computing stationary-geometry readout"),
    LatticeNode("completeness_frontier", "L3", (), "Factor-complete product-grid discernment across compositions"),
    LatticeNode("sup", "L4", ("sup",), "Non-monotonic grounded / stratified-NAF defeat over monotone base"),
)

LATTICE_EDGES: tuple[LatticeEdge, ...] = (
    LatticeEdge("carrier", "match", "strict_precedence", "match requires typed ground atom carrier"),
    LatticeEdge("carrier", "cl1", "strict_precedence", "Cl1 requires atom and rule carriers"),
    LatticeEdge("carrier", "composition", "strict_precedence", "composition requires binary relation carrier"),
    LatticeEdge("cl1", "cl_star", "strict_precedence", "Cl* iterates single-step Cl1 to least fixed point"),
    LatticeEdge("match", "addr", "strict_precedence", "addr selects argmax over match comparison vector"),
    LatticeEdge("cl_star", "pol", "strict_precedence", "pol partitions labels over settled Cl* closure"),
    LatticeEdge("composition", "nf", "strict_precedence", "nf quotients paths/spellings onto canonical metas"),
    LatticeEdge("composition", "inv", "strict_precedence", "inv is an anti-automorphism of composition"),
    LatticeEdge("carrier", "pi", "strict_precedence", "pi projects keyed state/relation coordinates"),
    LatticeEdge("carrier", "rho", "strict_precedence", "rho expresses stationary internal geometry"),
    LatticeEdge("pol", "completeness_frontier", "strict_precedence", "L3 composes multi-factor Epoch-I cells"),
    LatticeEdge("nf", "completeness_frontier", "strict_precedence", "L3 includes canonical quotient cells"),
    LatticeEdge("inv", "completeness_frontier", "strict_precedence", "L3 includes orientation-inversion cells"),
    LatticeEdge("pi", "completeness_frontier", "strict_precedence", "L3 includes projection-key cells"),
    LatticeEdge("addr", "completeness_frontier", "strict_precedence", "L3 composes multi-chain closure with addr"),
    LatticeEdge("cl_star", "sup", "strict_precedence", "sup non-monotonicity is defined against Cl* base"),
    LatticeEdge("pol", "sup", "strict_precedence", "sup stratified absence consults settled closure polarity"),
    LatticeEdge("carrier", "compare", "strict_precedence", "compare acts on ordering and quantity carriers"),
    LatticeEdge("carrier", "disj", "strict_precedence", "disj acts on finite branch carrier"),
    LatticeEdge("carrier", "sat", "strict_precedence", "sat acts on finite constraint_model carrier"),
    LatticeEdge("carrier", "exists", "strict_precedence", "exists acts on finite set carrier"),
    LatticeEdge("carrier", "cpl", "strict_precedence", "cpl acts on pointer_pair and coupling_matrix carriers"),
    LatticeEdge("carrier", "comm", "strict_precedence", "comm acts on coupling_matrix carrier"),
    LatticeEdge("carrier", "transduce", "strict_precedence", "transduce acts on resource_state carrier"),
    LatticeEdge("carrier", "flux", "strict_precedence", "flux acts on path_current carrier"),
    LatticeEdge("carrier", "quad", "strict_precedence", "quad acts on pointer_pair carrier"),
    LatticeEdge("carrier", "saddle", "strict_precedence", "saddle acts on game_tree and coupling_matrix carriers"),
    LatticeEdge("carrier", "cgr", "strict_precedence", "cgr acts on scale_morphism carrier"),
)

LATTICE_ANTICHAINS: dict[str, tuple[str, ...]] = {
    "l0_parallel": ("match", "cl1", "composition"),
    "l1_parallel": ("cl_star", "addr"),
    "l2_parallel": ("pol", "nf", "inv", "pi", "rho"),
    "epoch_ii_parallel": ("cpl", "comm", "transduce", "flux", "quad", "saddle", "cgr"),
}


def derive_operator_lattice() -> OperatorLattice:
    """Validate the authored coarse whole-operator extension-round presentation
    (`LATTICE_NODES` / `LATTICE_EDGES`) and check all parallel antichains via `DependencyPoset`.

    Note on grain: `derive_operator_lattice()` models coarse whole-operator staging rounds.
    In `epoch_ii_parallel`, `cpl`, `comm`, `transduce`, `flux`, `quad`, `saddle`, and `cgr`
    are pairwise incomparable as whole operators because each operator owns a standalone base
    facet over its typed carrier. For programmatically extracted facet-level law and oracle
    dependencies (such as `quad < cgr` on `covariance_clumping_q` and `cpl < saddle` on
    `desirability/linear_bellman_q`), call `derive_facet_dependency_graph()`.
    """

    deps: dict[str, list[str]] = {n.node_id: [] for n in LATTICE_NODES}
    for edge in LATTICE_EDGES:
        if edge.relation == "strict_precedence":
            deps[edge.target].append(edge.source)
    poset = DependencyPoset.from_presentation(
        [n.node_id for n in LATTICE_NODES],
        deps,
    )
    for ac_id, members in LATTICE_ANTICHAINS.items():
        for i, a in enumerate(members):
            for b in members[i + 1:]:
                if not poset.incomparable(a, b):
                    raise ExtensionCalculusError(
                        f"Declared antichain {ac_id!r} contains comparable pair ({a!r}, {b!r})"
                    )
    return OperatorLattice(
        nodes=LATTICE_NODES,
        edges=LATTICE_EDGES,
        poset=poset,
        antichains=LATTICE_ANTICHAINS,
    )


def verify_lattice_antichains() -> dict[str, Any]:
    """Verify 21-operator coverage and semantic `Frontier` antichain soundness on every round."""

    lat = derive_operator_lattice()
    covered_ops = sorted({op for n in lat.nodes for op in n.operators})
    # Verify L0 parallel block is a genuine Frontier over {"carrier"}
    base_l0 = lat.poset.domain({"carrier"})
    f_l0 = lat.poset.frontier(base_l0, lat.antichains["l0_parallel"])
    # Verify Epoch-II parallel block is a genuine Frontier over {"carrier"}
    f_ep2 = lat.poset.frontier(base_l0, lat.antichains["epoch_ii_parallel"])
    return {
        "covered_operator_count": len(covered_ops),
        "covered_operators": tuple(covered_ops),
        "l0_frontier": f_l0,
        "epoch_ii_frontier": f_ep2,
        "all_antichains_incomparable": True,
    }


FacetKey = tuple[str, str, str]


def _encode_facet_key(key: FacetKey | str) -> str:
    if isinstance(key, str):
        return key
    if len(key) != 3:
        raise ExtensionCalculusError(f"FacetKey must be a 3-tuple (operator, carrier, facet); got {key!r}")
    return f"{key[0]}::{key[1]}::{key[2]}"


@dataclass(frozen=True)
class FacetDependencyEdge:
    """One programmatically extracted strict prerequisite edge `source < target` between
    claim-bearing `(operator, carrier, facet)` entries in `qsd.registry.REGISTRY`."""

    source: FacetKey
    target: FacetKey
    source_kind: str  # "ast_call_graph" or "fiber_disposition_context"
    evidence: str


@dataclass(frozen=True)
class FacetCoemergenceLink:
    """Co-emergent coupling `left ≍ right` between two facets that each possess a standalone
    minimal definition (`rank == 0` capable) yet couple across multi-step composition in
    `CONTRAST_FIBER_DISPOSITION_RULES`."""

    left: FacetKey
    right: FacetKey
    evidence: str


@dataclass(frozen=True)
class FacetDependencyGraph:
    """Fine-grained `(operator, carrier, facet)` dependency poset extracted programmatically
    from executable oracle/teacher call graphs and `cells.py` fiber-disposition rules."""

    nodes: tuple[FacetKey, ...]
    edges: tuple[FacetDependencyEdge, ...]
    coemergent_links: tuple[FacetCoemergenceLink, ...]
    poset: DependencyPoset

    def facet_precedes(self, source: FacetKey | str, target: FacetKey | str) -> bool:
        """True iff `source < target` in the transitive facet dependency order."""

        return self.poset.lt(_encode_facet_key(source), _encode_facet_key(target))

    def facet_incomparable(self, a: FacetKey | str, b: FacetKey | str) -> bool:
        """True iff `a` and `b` are incomparable in the facet dependency order."""

        return self.poset.incomparable(_encode_facet_key(a), _encode_facet_key(b))

    def edges_between_operators(
        self,
        source_operator: str,
        target_operator: str,
    ) -> tuple[FacetDependencyEdge, ...]:
        """Return all direct extracted facet edges `(source_operator, ...) -> (target_operator, ...)`."""

        return tuple(
            e
            for e in self.edges
            if e.source[0] == source_operator and e.target[0] == target_operator
        )

    def standalone_base_facets(self, operator: str) -> tuple[FacetKey, ...]:
        """Return claim-bearing facets of `operator` with zero cross-operator facet prerequisites."""

        cross_targets = {
            e.target for e in self.edges if e.source[0] != e.target[0]
        }
        return tuple(k for k in self.nodes if k[0] == operator and k not in cross_targets)

    def compare_with_coarse_operator_lattice(
        self,
        coarse: OperatorLattice | None = None,
    ) -> dict[str, Any]:
        """Reconcile the coarse whole-operator staging poset (`derive_operator_lattice()`)
        with the fine facet-level poset:
        1. Verify that every operator in `epoch_ii_parallel` possesses at least one standalone
           base facet with zero cross-operator prerequisites (justifying parallel base-round entry);
        2. Report all cross-operator composite-facet precedence pairs `(op_a < op_b on specific facets)`."""

        lat = derive_operator_lattice() if coarse is None else coarse
        ep2_ops = lat.antichains["epoch_ii_parallel"]
        ep2_base_facets = {op: self.standalone_base_facets(op) for op in ep2_ops}
        all_ep2_have_standalone_base = all(len(v) >= 1 for v in ep2_base_facets.values())
        cross_operator_edges = tuple(e for e in self.edges if e.source[0] != e.target[0])
        return {
            "epoch_ii_parallel_operators": ep2_ops,
            "epoch_ii_standalone_base_facets": ep2_base_facets,
            "all_epoch_ii_have_standalone_base_facet": all_ep2_have_standalone_base,
            "cross_operator_facet_edges": cross_operator_edges,
        }


_CONTEXT_CONDITION_TO_PREREQUISITE_FACET: dict[str, FacetKey] = {
    "closure_support": ("Cl", "atom", "horn/least_fixed_point"),
    "closure_truth_state": ("Cl", "atom", "horn/least_fixed_point"),
    "policy_partition": ("pol", "label", "partition/closed_vs_open"),
}

_AXIS_TO_PRIMARY_FACET: dict[str, FacetKey] = {
    "polarity": ("neg", "atom", "polarity/involution"),
    "policy_partition": ("pol", "label", "partition/closed_vs_open"),
}


def derive_facet_dependency_graph() -> FacetDependencyGraph:
    """Programmatically extract the fine `(operator, carrier, facet)` dependency poset across
    all claim-bearing entries in `qsd.registry.REGISTRY` from:
    1. Live Python AST call-graph analysis across `qsd/epoch_i.py`, `qsd/pointer_action.py`,
       and `qsd/weave.py` (mapping each entry's `(oracle, teacher)` functions and tracing
       intra-package helper calls and function-reference runner arguments); and
    2. Context-conditioned contrast rules in `qsd.cells.CONTRAST_FIBER_DISPOSITION_RULES`
       where an axis's operative verdict is explicitly conditioned on an upstream closure state."""

    from .cells import CONTRAST_FIBER_DISPOSITION_RULES
    from .registry import REGISTRY

    qsd_dir = Path(__file__).resolve().parent
    module_aliases = {"_ep1": "epoch_i", "_pa": "pointer_action"}
    calls: dict[tuple[str, str], set[tuple[str, str]]] = {}
    mod_funcs_by_module: dict[str, dict[str, ast.FunctionDef]] = {}

    for mod_name in ("epoch_i", "pointer_action", "weave"):
        tree = ast.parse((qsd_dir / f"{mod_name}.py").read_text(encoding="utf-8"))
        mod_funcs = {
            node.name: node for node in tree.body if isinstance(node, ast.FunctionDef)
        }
        mod_funcs_by_module[mod_name] = mod_funcs
        for fn_name, fn_node in mod_funcs.items():
            callees: set[tuple[str, str]] = set()
            for sub in ast.walk(fn_node):
                if isinstance(sub, ast.Call):
                    if isinstance(sub.func, ast.Name):
                        callees.add((mod_name, sub.func.id))
                    elif isinstance(sub.func, ast.Attribute) and isinstance(sub.func.value, ast.Name):
                        target_mod = module_aliases.get(sub.func.value.id)
                        if target_mod is not None:
                            callees.add((target_mod, sub.func.attr))
                    for arg in (*sub.args, *(kw.value for kw in sub.keywords)):
                        if isinstance(arg, ast.Name) and arg.id in mod_funcs:
                            callees.add((mod_name, arg.id))
            calls[(mod_name, fn_name)] = callees

    claim_entries = tuple(e for e in REGISTRY if e.claim_bearing)
    nodes = tuple(e.key for e in claim_entries)
    owner_map: dict[tuple[str, str], list[FacetKey]] = {}
    for entry in claim_entries:
        owner_map.setdefault((entry.module, entry.oracle), []).append(entry.key)
        if entry.teacher is not None:
            owner_map.setdefault((entry.module, entry.teacher), []).append(entry.key)

    edge_map: dict[tuple[FacetKey, FacetKey], FacetDependencyEdge] = {}

    # 1. Extract AST call-graph edges across registered (oracle, teacher) functions
    for entry in claim_entries:
        roots = [(entry.module, entry.oracle)]
        if entry.teacher is not None:
            roots.append((entry.module, entry.teacher))
        seen = set(roots)
        stack = list(roots)
        while stack:
            cur = stack.pop()
            for nxt in sorted(calls.get(cur, ())):
                if nxt in owner_map:
                    for prereq_key in owner_map[nxt]:
                        if prereq_key != entry.key:
                            pair = (prereq_key, entry.key)
                            edge_map.setdefault(
                                pair,
                                FacetDependencyEdge(
                                    source=prereq_key,
                                    target=entry.key,
                                    source_kind="ast_call_graph",
                                    evidence=f"{entry.module}.{entry.oracle}"
                                    + (f"|{entry.teacher}" if entry.teacher else "")
                                    + f" -> {nxt[0]}.{nxt[1]}",
                                ),
                            )
                if nxt not in seen and nxt in calls:
                    seen.add(nxt)
                    stack.append(nxt)

    # 2. Extract context-conditioned upstream closure prerequisites and co-emergence links
    #    from cells.py + oracle AST parameter inspection:
    #    - If the target oracle's signature takes a settled closure collection (e.g. `closed_atoms`
    #      in `apply_policy`), the upstream context is a strict `<` prerequisite;
    #    - If the target oracle operates standalone on a single carrier element (e.g. `negate(atom)`),
    #      context conditioning in `signed_horn_query` records co-emergence (`≍`) rather than `<`.
    oracle_param_names: dict[FacetKey, frozenset[str]] = {}
    for entry in claim_entries:
        fn_ast = mod_funcs_by_module[entry.module].get(entry.oracle)
        if fn_ast is not None:
            oracle_param_names[entry.key] = frozenset(a.arg for a in fn_ast.args.args)
        else:
            oracle_param_names[entry.key] = frozenset()

    coemergent_map: dict[tuple[FacetKey, FacetKey], FacetCoemergenceLink] = {}
    node_set = set(nodes)
    for rule in CONTRAST_FIBER_DISPOSITION_RULES:
        if len(rule.owning_law_ids) != 1:
            continue
        tgt_key = _AXIS_TO_PRIMARY_FACET.get(rule.axis)
        if tgt_key is None or tgt_key not in node_set:
            continue
        params = oracle_param_names.get(tgt_key, frozenset())
        takes_settled_closure = any("closed" in p or "closure" in p for p in params)
        for cond_key, _ in rule.conditions:
            src_key = _CONTEXT_CONDITION_TO_PREREQUISITE_FACET.get(cond_key)
            if src_key is None or src_key not in node_set or src_key == tgt_key:
                continue
            if takes_settled_closure and (tgt_key, src_key) not in edge_map:
                edge_map.setdefault(
                    (src_key, tgt_key),
                    FacetDependencyEdge(
                        source=src_key,
                        target=tgt_key,
                        source_kind="fiber_disposition_context",
                        evidence=f"CONTRAST_FIBER_DISPOSITION_RULES[{rule.rule_id}] + {tgt_key[2]}({sorted(params)})",
                    ),
                )
            else:
                pair_sorted = tuple(sorted((tgt_key, src_key), key=_encode_facet_key))
                coemergent_map.setdefault(
                    (pair_sorted[0], pair_sorted[1]),
                    FacetCoemergenceLink(
                        left=pair_sorted[0],
                        right=pair_sorted[1],
                        evidence=f"CONTRAST_FIBER_DISPOSITION_RULES[{rule.rule_id}] couples standalone {tgt_key[0]} with {src_key[0]}",
                    ),
                )

    edges = tuple(
        sorted(
            edge_map.values(),
            key=lambda e: (_encode_facet_key(e.source), _encode_facet_key(e.target)),
        )
    )
    coemergent_links = tuple(
        sorted(
            coemergent_map.values(),
            key=lambda c: (_encode_facet_key(c.left), _encode_facet_key(c.right)),
        )
    )
    deps: dict[str, list[str]] = {_encode_facet_key(k): [] for k in nodes}
    for edge in edges:
        deps[_encode_facet_key(edge.target)].append(_encode_facet_key(edge.source))

    poset = DependencyPoset.from_presentation(
        [_encode_facet_key(k) for k in nodes],
        deps,
    )
    return FacetDependencyGraph(
        nodes=nodes,
        edges=edges,
        coemergent_links=coemergent_links,
        poset=poset,
    )
