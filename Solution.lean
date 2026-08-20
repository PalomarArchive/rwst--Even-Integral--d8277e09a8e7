/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
import SZ.Classification
import SZ.QuadraticDesign

/-!
# The comparator solution: the real development

The counterpart of `Challenge.lean`.  Where the challenge *states* the certified theorems
(against Mathlib alone, with `sorry` proofs), this file simply **imports the actual proofs**, so
that the constants comparator is asked about are present in this module's environment with their
genuine proofs and their genuine definitional dependencies:

* `SZ.quadPisot_notMem_S_of_two_lt`, `SZ.isQuadPisot_silver` — Theorem A, the consequence for
  [Dub06EO] Problem 5, and the instance that keeps it from being vacuous
  (`SZ/Classification.lean`);
* `SZ.quadPisot_mem_S_iff`, `SZ.quadPisot_mem_MahlerZ`, `SZ.isQuadPisot_golden` — Theorem B, the
  quadratic Pisot classification in both directions (`SZ/Classification.lean`);
* `SZ.floor_silver_pell`, `SZ.even_floor_silver`, `SZ.silver_mem_MahlerZ` — Theorem C, the Pell
  orbit of `1 + √2`, its parity, and `1 + √2 ∈ 𝒵` (`SZ/Silver.lean`);
* `SZ.dvd_floor_of_neg` — Theorem D, designed total divisibility (`SZ/PellDesign.lean`) — and
  `SZ.eventually_composite`, its arithmetic corollary (`SZ/QuadraticDesign.lean`).

These two imports are the two roots of the development's import graph, so this module's
environment is the whole of `SZ/`: `SZ.Classification` pulls in `SZ.Silver`, `SZ.Tijdeman`,
`SZ.QuadThm6` and `SZ.GoldenS`, hence `SZ.PellDesign`, `SZ.Trace` and `SZ.Defs`; and
`SZ.QuadraticDesign` adds the composite corollary and its instances.  All nine modules are
sorry-free and std3, and none is expensive — the whole library builds in seconds — so there is
no need for the second, quarantined solution module that a development with `native_decide`
calls would require.

There is deliberately no content here.  Anything proved *in this file* would be outside the scope
of what comparator checks against the challenge, so the file must stay a pure re-export of the
development.
-/
