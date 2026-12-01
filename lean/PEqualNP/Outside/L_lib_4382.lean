import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace PEqualNP.Outside.L_lib_4382_aux

def bit (k : Nat) (b : Bool) : ZMod k := if b then 1 else 0

def code (p : Fin 5 → Bool) : Nat := ∑ i : Fin 5, if p i then 2 ^ (i : Nat) else 0

def dataSet : Finset (Fin 5 → Bool) := Finset.univ.filter (fun p => (Finset.univ.filter (fun i => p i = true)).card ∈ ({1, 4} : Finset Nat))

private theorem preserves (k : Nat) (c : (Fin 5 → Bool) → ZMod k) (x : Fin 5 → Bool) (a : ZMod k)
    (hn : (∑ p ∈ dataSet, c p) = 1)
    (hx : ∀ i, (∑ p ∈ dataSet, c p * bit k (p i)) = bit k (x i))
    (hd : ∀ p ∈ dataSet, (∑ i, bit k (p i)) = a) : (∑ i, bit k (x i)) = a := by
  calc
    _ = ∑ i, ∑ p ∈ dataSet, c p * bit k (p i) := Finset.sum_congr rfl (fun i _ => (hx i).symm)
    _ = ∑ p ∈ dataSet, ∑ i, c p * bit k (p i) := Finset.sum_comm
    _ = ∑ p ∈ dataSet, c p * a := Finset.sum_congr rfl (fun p hp => by rw [← Finset.mul_sum, hd p hp])
    _ = a := by rw [← Finset.sum_mul, hn, one_mul]

def coeffs2 : Nat → List (Nat × Nat)
  | 0 => [(1, 1), (2, 1), (4, 1), (8, 1), (15, 1)]
  | 1 => [(1, 1)]
  | 2 => [(2, 1)]
  | 3 => [(4, 1), (8, 1), (15, 1)]
  | 4 => [(4, 1)]
  | 5 => [(2, 1), (8, 1), (15, 1)]
  | 6 => [(1, 1), (8, 1), (15, 1)]
  | 7 => [(1, 1), (2, 1), (4, 1)]
  | 8 => [(8, 1)]
  | 9 => [(2, 1), (4, 1), (15, 1)]
  | 10 => [(1, 1), (4, 1), (15, 1)]
  | 11 => [(1, 1), (2, 1), (8, 1)]
  | 12 => [(1, 1), (2, 1), (15, 1)]
  | 13 => [(1, 1), (4, 1), (8, 1)]
  | 14 => [(2, 1), (4, 1), (8, 1)]
  | 15 => [(15, 1)]
  | 16 => [(16, 1)]
  | 17 => [(2, 1), (4, 1), (23, 1)]
  | 18 => [(1, 1), (4, 1), (23, 1)]
  | 19 => [(1, 1), (2, 1), (16, 1)]
  | 20 => [(1, 1), (2, 1), (23, 1)]
  | 21 => [(1, 1), (4, 1), (16, 1)]
  | 22 => [(2, 1), (4, 1), (16, 1)]
  | 23 => [(23, 1)]
  | 24 => [(1, 1), (2, 1), (27, 1)]
  | 25 => [(1, 1), (8, 1), (16, 1)]
  | 26 => [(2, 1), (8, 1), (16, 1)]
  | 27 => [(27, 1)]
  | 28 => [(4, 1), (8, 1), (16, 1)]
  | 29 => [(29, 1)]
  | 30 => [(30, 1)]
  | 31 => [(1, 1), (2, 1), (4, 1), (8, 1), (16, 1)]
  | _ => []

def witness2 (x p : Fin 5 → Bool) : ZMod 2 := ((coeffs2 (code x)).lookup (code p)).getD 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem cert2 : ∀ x : Fin 5 → Bool, (∑ p ∈ dataSet, witness2 x p) = 1 ∧
    ∀ i, (∑ p ∈ dataSet, witness2 x p * bit 2 (p i)) = bit 2 (x i) := by decide

def coeffs4 : Nat → List (Nat × Nat)
  | 0 => [(15, 1), (23, 1), (27, 1), (29, 1), (30, 1)]
  | 1 => [(1, 1)]
  | 2 => [(2, 1)]
  | 3 => [(1, 3), (4, 1), (8, 1), (16, 1), (29, 2), (30, 1)]
  | 4 => [(4, 1)]
  | 5 => [(1, 3), (2, 1), (8, 1), (16, 1), (27, 2), (30, 1)]
  | 6 => [(1, 2), (2, 2), (8, 1), (16, 1), (27, 2), (30, 1)]
  | 7 => [(1, 3), (8, 2), (16, 2), (27, 1), (29, 1)]
  | 8 => [(8, 1)]
  | 9 => [(1, 3), (2, 1), (4, 1), (16, 1), (23, 2), (30, 1)]
  | 10 => [(1, 2), (2, 2), (4, 1), (16, 1), (23, 2), (30, 1)]
  | 11 => [(1, 3), (4, 2), (16, 2), (23, 1), (29, 1)]
  | 12 => [(1, 2), (2, 1), (4, 2), (16, 1), (23, 2), (30, 1)]
  | 13 => [(1, 3), (2, 2), (16, 2), (23, 1), (27, 1)]
  | 14 => [(1, 3), (15, 2), (23, 1), (27, 1), (29, 1), (30, 1)]
  | 15 => [(15, 1)]
  | 16 => [(16, 1)]
  | 17 => [(1, 3), (2, 1), (4, 1), (8, 1), (15, 2), (30, 1)]
  | 18 => [(1, 2), (2, 2), (4, 1), (8, 1), (15, 2), (30, 1)]
  | 19 => [(1, 3), (4, 2), (8, 2), (15, 1), (29, 1)]
  | 20 => [(1, 2), (2, 1), (4, 2), (8, 1), (15, 2), (30, 1)]
  | 21 => [(1, 3), (2, 2), (8, 2), (15, 1), (27, 1)]
  | 22 => [(1, 3), (15, 1), (23, 2), (27, 1), (29, 1), (30, 1)]
  | 23 => [(23, 1)]
  | 24 => [(1, 2), (2, 1), (4, 1), (8, 2), (15, 2), (30, 1)]
  | 25 => [(1, 3), (2, 2), (4, 2), (15, 1), (23, 1)]
  | 26 => [(1, 3), (15, 1), (23, 1), (27, 2), (29, 1), (30, 1)]
  | 27 => [(27, 1)]
  | 28 => [(1, 3), (15, 1), (23, 1), (27, 1), (29, 2), (30, 1)]
  | 29 => [(29, 1)]
  | 30 => [(30, 1)]
  | 31 => [(1, 1), (2, 1), (4, 1), (8, 1), (16, 1)]
  | _ => []

def witness4 (x p : Fin 5 → Bool) : ZMod 4 := ((coeffs4 (code x)).lookup (code p)).getD 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem cert4 : ∀ x : Fin 5 → Bool, (∑ p ∈ dataSet, witness4 x p) = 1 ∧
    ∀ i, (∑ p ∈ dataSet, witness4 x p * bit 4 (p i)) = bit 4 (x i) := by decide

end PEqualNP.Outside.L_lib_4382_aux

open PEqualNP.Outside.L_lib_4382_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem PEqualNP.Outside.L_lib_4382 : let weightRel : Finset Nat → Finset (Fin 5 → Bool) := fun W => Finset.univ.filter (fun p => (Finset.univ.filter (fun i => p i = true)).card ∈ W)
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
  @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
(weightRel {1, 4}).card = 10 ∧
  hull 3 (weightRel {1, 4}) = weightRel {1, 4} ∧
  hull 2 (weightRel {1, 4}) = Finset.univ ∧
  hull 4 (weightRel {1, 4}) = Finset.univ := by
  intro wr b H hull
  classical
  have closed (k : Nat) (hc : ∀ p : Fin 5 → Bool, p ∈ dataSet ↔ (∑ i, bit k (p i)) = (1 : ZMod k)) :
      hull k (wr {1, 4}) = wr {1, 4} := by
    ext x
    change x ∈ Finset.univ.filter _ ↔ x ∈ dataSet
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨c, hn, hx⟩
      exact (hc x).2 (preserves k c x 1 hn hx (fun p hp => (hc p).1 hp))
    · intro hx
      refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
      · change (∑ p ∈ dataSet, if p = x then (1 : ZMod k) else 0) = 1
        simp [hx]
      · intro i
        change (∑ p ∈ dataSet, (if p = x then (1 : ZMod k) else 0) * bit k (p i)) = bit k (x i)
        simp [ite_mul, hx]
  refine ⟨by decide, closed 3 (by decide), ?_, ?_⟩
  · apply Finset.eq_univ_of_forall
    intro x
    simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨witness2 x, cert2 x⟩
  · apply Finset.eq_univ_of_forall
    intro x
    simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨witness4 x, cert4 x⟩
