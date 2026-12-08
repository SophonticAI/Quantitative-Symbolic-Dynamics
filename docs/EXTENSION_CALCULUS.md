# The Exact Extension Calculus

*Machine-checked in [`lean/QSD/ExtensionCalculus.lean`](../lean/QSD/ExtensionCalculus.lean) and executable over finite carriers in [`qsd/extension_calculus.py`](../qsd/extension_calculus.py). Formalizes incremental realization over strict dependency posets: separating semantic dependency categories from presentation coordinates, decomposing multi-step extensions into iterated dependent sums (**Theorem A**), establishing unconditional sibling **Exchange**, deriving antichain **Frontiers**, discharging parallel product factorization through locality-stable presentations (**Theorem T3**), and proving **both formal falsifiers** separating sequential, dependent-sum, and parallel-product composition.*

---

## 1. Semantic Dependency Categories vs. Computational Presentations

A central failure mode in incremental construction formalisms is letting presentation data (enumeration order, duplicate edges, or a chosen numerical rank certificate) leak into semantic identity, turning an implementation coordinate into a mathematical distinction.

`QSD.ExtensionCalculus` eliminates this coordinate leakage at the type level by splitting:

1. **`DependencyCategory` (Semantic Object):** Carries only the component type `Component : Type u` and the strict prerequisite relation `Lt : Component → Component → Prop`, with `lt_irrefl`, `lt_trans`, and `finite` living strictly in `Prop`. By proof irrelevance (`DependencyCategory.ext'`), any two constructions with the same carrier and transitive prerequisite relation are propositionally equal.
2. **`DependencyPresentation` (Computational Parameter):** Carries decidable equality, an explicit component list, direct edge lists `deps : C → List C`, and a strict rank witness `rank : C → Nat` (`d ∈ deps c → rank d < rank c`), connected to `P.Lt` by the **Generation Theorem** (`DependencyPresentation.chain_iff : DepChain Q.deps d c ↔ P.Lt d c`).

### Coordinate-Invariance Acceptance Theorems (`ExtensionCalculus.lean`)

- **`categoryOfEdges_rank_irrelevant` (`rfl`):** Changing one valid rank function to another produces the **definitionally identical** `DependencyCategory`.
- **`categoryOfEdges_enumeration_irrelevant` (`rfl`):** Reordering or duplicating the component enumeration list produces the **definitionally identical** `DependencyCategory`.
- **`categoryOfEdges_relation_invariant`:** Changing direct edge lists (`deps₁` vs. `deps₂`) while preserving transitive `DepChain` reachability produces the exact same `DependencyCategory`.
- **`Witnesses.no_rank_for_cycle`:** A cyclic dependency admits no strict rank certificate (`False`), proving acyclicity is claim-bearing rather than decorative.

---

## 2. Build Domains, Contravariant Realization Presheaves, & Obstructions

- **`BuildDomain P`:** Down-closed subsets of `P.Component` (`c ∈ A ∧ d < c ⇒ d ∈ A`). By `BuildDomain.ext`, pointwise-equivalent membership is domain equality, and domain inclusion `A ⊆ B` is a `Prop` (`subset_antisymm`).
- **`Attachable A c`:** Component `c` is absent from `A` (`¬ A.mem c`) while its entire prerequisite boundary lies inside `A` (`∀ d, d < c → A.mem d`).
- **`RealizationFamily P`:** A contravariant presheaf assigning a type `Realization A` to each `BuildDomain P` with functorial restriction `restrict : A ⊆ B → Realization B → Realization A` satisfying `restrict_id` and `restrict_comp`. Because `A ⊆ B` is a `Prop`, no higher coherence tower arises.
- **`ExtensionFiber R (h : A ⊆ B) x`:** `{ y : R.Realization B // R.restrict h y = x }`. Over `subset_refl A`, `ExtensionFiber` is a canonical subsingleton (`identity_subsingleton`).
- **`Obstructed R h x`:** Proved emptiness `ExtensionFiber R h x → False` — never a failed heuristic search. By `obstruction_persists`, any obstruction across `A ⊆ B` blocks every larger composite extension `A ⊆ B ⊆ C`.

---

## 3. Theorem A (Iterated Extension Decomposition) & Unconditional Exchange

Given an `InsertionWalk P A B` (or strict novelty-enforcing `LinearExtensionChain P A B` where `cᵢ ∉ Aᵢ` at every step):

- **`theoremA` / `theoremA_linear`:** Constructive bijection
  $$\mathrm{ExtensionFiber}_R(A \subseteq B,\, x) \;\simeq\; \Sigma_{e_1 : \mathrm{Ext}(A \subseteq A_1,\, x)} \Sigma_{e_2 : \mathrm{Ext}(A_1 \subseteq A_2,\, e_1)} \cdots \mathbf{1}.$$
- **`orderIndependence`:** Between fixed endpoints `A` and `B`, any two insertion walks `ch₁, ch₂` induce constructively equivalent iterated witness types (`IteratedWitness R ch₁ x ≃ IteratedWitness R ch₂ x`). A linear walk is a route, never a coordinate.
- **`exchange` (Unconditional Sibling Exchange):** For any two boundary-ready components `c, c'` over `A`, `A.insert c.insert c' = A.insert c'.insert c` (`insert_comm`), inducing an **unconditional** equivalence of dependent sums:
  $$\Sigma_{e : \mathrm{Ext}(A,\, c,\, x)} \mathrm{Ext}(A \cup \{c\},\, c',\, e) \;\simeq\; \Sigma_{e' : \mathrm{Ext}(A,\, c',\, x)} \mathrm{Ext}(A \cup \{c'\},\, c,\, e').$$
  No locality assumption is required for `exchange` because the dependent sum `Σ` carries cross-sibling interaction.

---

## 4. Derived Antichain Frontiers, Theorem T3, & Canonicity

- **Derived Antichain Law (`attachable_incomparable`, `Frontier.antichain`):** Any two components `c, c'` attachable over the same domain `A` satisfy `¬(c < c')` and `¬(c' < c)`. A semantic `Frontier P A` (duplicate-free list of attachable components) is therefore **automatically** an antichain, and permuting its presentation preserves both the inserted domain (`Frontier.perm_domain_eq`) and the parallel product up to constructive equivalence via the orderless representation `FrontierProductPi` (`Frontier.productPerm`).
- **Generic Locality Interface (`AttachmentPresentation`) & Theorem T3 (`frontierFactorizationOfPresentation`):** Strengthening the dependent sum of `exchange` to an **independent Cartesian product** of base fibers requires locality: attaching `c'` must not alter the matching data `matchOf c` read by sibling `c` (`matchStable`). Whenever `R` admits an `AttachmentPresentation`, `deriveFrontierTransport` discharges `FrontierTransport` automatically and proves:
  $$\mathrm{ExtensionFiber}_R\!\left(A \subseteq A \cup F,\, x\right) \;\simeq\; \prod_{c \in F} \mathrm{ExtensionFiber}_R\!\left(A \subseteq A \cup \{c\},\, x\right).$$
- **Canonicity (`canonicity`):** If every single-component attachment fiber is a subsingleton (`SingleFibersSubsingleton R`), every composite extension fiber along every walk is a subsingleton (`y = z`) — certifying uniqueness and zero branching without conflating uniqueness with existence.

---

## 5. Both Formal Falsifiers (`ExtensionCalculus.Witnesses` & `qsd/extension_calculus.py`)

| Falsifier | Lean 4 Theorem | Python Witness | Mathematical Boundary Proved |
| :--- | :--- | :--- | :--- |
| **Cross-Level Conflict** | `Witnesses.conflict_total_obstructed` | `conflict_falsifier_witness()` | Components `c2, c3` both depend on `c1`; `c2` requires `c1 = True` and `c3` requires `c1 = False`. Chains `∅ → {c1, c2}` (`c12Witness`) and `∅ → {c1, c3}` (`c13Witness`) are each inhabited, yet `∅ → {c1, c2, c3}` is **provably obstructed**. Existential branch inhabitation across levels does not imply global existence. |
| **Sibling Cross-Support** | `Witnesses.no_sibling_transport`, `Witnesses.no_presentation_for_sibFamily` | `sibling_transport_falsifier_witness()` | Independent siblings `s1, s2` with cross-support `f(s1) = f(s2)` when both are present: over `∅`, the `s2` base fiber has `2` distinct inhabitants (`True ≠ False`), whereas after attaching `s1 ↦ True` the `s2` fiber collapses to `1` inhabitant (`post_subsingleton`). Unconditional `exchange` still holds (`2 = 2`), but **no `FrontierTransport` bijection or `AttachmentPresentation` can exist** (`4 ≠ 2`). |
