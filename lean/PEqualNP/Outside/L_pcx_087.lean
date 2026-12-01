import Mathlib.InformationTheory.Hamming

theorem PEqualNP.Outside.L_pcx_087 : ∀ (n : ℕ) (u u' v v' : Fin n → Bool), hammingDist u v ≤ hammingDist u v' + hammingDist u' v' + hammingDist u' v := by
  intro n u u' v v'
  calc
    hammingDist u v ≤ hammingDist u v' + hammingDist v' v := hammingDist_triangle _ _ _
    _ ≤ hammingDist u v' + (hammingDist u' v' + hammingDist u' v) := Nat.add_le_add_left (hammingDist_triangle_left v' v u') _
    _ = _ := (Nat.add_assoc _ _ _).symm
