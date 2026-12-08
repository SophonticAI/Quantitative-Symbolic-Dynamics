/-
Copyright (c) 2025-2026 Sophontic Inc. (Julian D. Michels).
Licensed under CC-BY-4.0 (no patent license granted); see ../LICENSE.

Quantitative Symbolic Dynamics (QSD) — Root Formalization Module.
Imports all 21-operator exact rational (`QRat`) carrier, Epoch-I, Epoch-II,
Exact Extension Calculus, and Compound Weave Algebra / Transduction Routing modules.
All theorems are completely proved with zero custom axioms, relying solely on
Lean 4's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

import QSD.Carriers
import QSD.EpochI
import QSD.EpochII
import QSD.ExtensionCalculus
import QSD.Weave
