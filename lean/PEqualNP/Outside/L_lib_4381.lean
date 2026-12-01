import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace PEqualNP.Outside.L_lib_4381_aux

def bit (k : Nat) (b : Bool) : ZMod k := if b then 1 else 0

def code (p : Fin 4 → Bool) : Nat := ∑ i : Fin 4, if p i then 2 ^ (i : Nat) else 0

def dataSet : Finset (Fin 4 → Bool) := Finset.univ.filter (fun p => (Finset.univ.filter (fun i => p i = true)).card ∈ ({2} : Finset Nat))

private theorem preserves (k : Nat) (c : (Fin 4 → Bool) → ZMod k) (x : Fin 4 → Bool) (a : ZMod k)
    (hn : (∑ p ∈ dataSet, c p) = 1)
    (hx : ∀ i, (∑ p ∈ dataSet, c p * bit k (p i)) = bit k (x i))
    (hd : ∀ p ∈ dataSet, (∑ i, bit k (p i)) = a) : (∑ i, bit k (x i)) = a := by
  calc
    _ = ∑ i, ∑ p ∈ dataSet, c p * bit k (p i) := Finset.sum_congr rfl (fun i _ => (hx i).symm)
    _ = ∑ p ∈ dataSet, ∑ i, c p * bit k (p i) := Finset.sum_comm
    _ = ∑ p ∈ dataSet, c p * a := Finset.sum_congr rfl (fun p hp => by rw [← Finset.mul_sum, hd p hp])
    _ = a := by rw [← Finset.sum_mul, hn, one_mul]

def coeffs2 : Nat → List (Nat × Nat)
  | 0 => [(3, 1), (5, 1), (6, 1)]
  | _ => []

def witness2 (x p : Fin 4 → Bool) : ZMod 2 := ((coeffs2 (code x)).lookup (code p)).getD 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem cert2 : let x : Fin 4 → Bool := fun _ => false; (∑ p ∈ dataSet, witness2 x p) = 1 ∧
    ∀ i, (∑ p ∈ dataSet, witness2 x p * bit 2 (p i)) = bit 2 (x i) := by decide

end PEqualNP.Outside.L_lib_4381_aux

open PEqualNP.Outside.L_lib_4381_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem PEqualNP.Outside.L_lib_4381 : let weightRel : Finset Nat → Finset (Fin 4 → Bool) := fun W => Finset.univ.filter (fun p => (Finset.univ.filter (fun i => p i = true)).card ∈ W)
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
(weightRel {2}).card = 6 ∧
  hull 4 (weightRel {2}) = weightRel {2} ∧
  hull 3 (weightRel {2}) = weightRel {2} ∧
  hull 2 (weightRel {2}) ≠ weightRel {2} := by
  intro wr b H hull
  classical
  have closed (k : Nat) (hc : ∀ p : Fin 4 → Bool, p ∈ dataSet ↔ (∑ i, bit k (p i)) = (2 : ZMod k)) :
      hull k (wr {2}) = wr {2} := by
    ext x
    change x ∈ Finset.univ.filter _ ↔ x ∈ dataSet
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, hn, hx⟩
      exact (hc x).2 (preserves k c x 2 hn hx (fun p hp => (hc p).1 hp))
    · intro hx
      refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
      · change (∑ p ∈ dataSet, if p = x then (1 : ZMod k) else 0) = 1
        simp [hx]
      · intro i
        change (∑ p ∈ dataSet, (if p = x then (1 : ZMod k) else 0) * bit k (p i)) = bit k (x i)
        simp [ite_mul, hx]
  refine ⟨by decide, closed 4 (by decide), closed 3 (by decide), ?_⟩
  intro eqSets
  let x : Fin 4 → Bool := fun _ => false
  have mem : x ∈ hull 2 (wr {2}) := by
    simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨witness2 x, cert2⟩
  rw [eqSets] at mem
  exact (by decide : x ∉ dataSet) mem
