import PEqualNP.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Ring.Parity

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in

theorem PEqualNP.Outside.L_pcx_082 :
    ∀ (S : Finset (Fin 4)), S.Nonempty → ((Finset.univ : Finset ((Fin 4 → Bool) × (Fin 4 → Bool))).filter (fun p => PEqualNP.ProofComplexity.ipGadget p.1 = false ∧ PEqualNP.ProofComplexity.ipGadget p.2 = true ∧ Odd (S.filter (fun j => p.1 j ≠ p.2 j)).card)).card = 32 := by
  decide +kernel
