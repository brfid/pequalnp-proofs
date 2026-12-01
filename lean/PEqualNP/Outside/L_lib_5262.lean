import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace PEqualNP.Outside.L_lib_5262_aux

def bits (n : Nat) (k : Fin 6) : Bool := n.testBit k.val

def enc (p : Fin 6 → Bool) : Nat := ∑ k : Fin 6, if p k then 2 ^ (k : Nat) else 0

def bval (b : Bool) : ZMod 4 := if b then 1 else 0

def rel : Finset (Fin 6 → Bool) := Finset.univ.filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 12, 22, 26, 37, 41, 51, 60, 61, 62, 63} : Finset Nat))

def slice (i j : Fin 6) (f : Bool) := rel.filter (fun p => (p i == p j) == f)

def cert (i j : Nat) : Bool × Nat × List (Nat × Nat) :=
  match i, j with
  | 0, 1 => (false, 38, [(1, 3), (2, 1), (37, 1)])
  | 0, 2 => (false, 14, [(1, 3), (3, 1), (12, 1)])
  | 0, 3 => (false, 14, [(1, 3), (3, 1), (12, 1)])
  | 0, 4 => (false, 39, [(1, 3), (3, 1), (37, 1)])
  | 0, 5 => (true, 14, [(0, 3), (2, 1), (12, 1)])
  | 1, 2 => (false, 13, [(2, 3), (3, 1), (12, 1)])
  | 1, 3 => (false, 13, [(2, 3), (3, 1), (12, 1)])
  | 1, 4 => (true, 13, [(0, 3), (1, 1), (12, 1)])
  | 1, 5 => (false, 23, [(2, 3), (3, 1), (22, 1)])
  | 2, 3 => (true, 13, [(0, 3), (1, 1), (12, 1)])
  | 2, 4 => (true, 23, [(0, 3), (1, 1), (22, 1)])
  | 2, 5 => (true, 27, [(0, 3), (1, 1), (26, 1)])
  | 3, 4 => (true, 27, [(0, 3), (1, 1), (26, 1)])
  | 3, 5 => (true, 23, [(0, 3), (1, 1), (22, 1)])
  | 4, 5 => (true, 13, [(0, 3), (1, 1), (12, 1)])
  | _, _ => (false, 0, [])

def coeff (cs : List (Nat × Nat)) (p : Fin 6 → Bool) : ZMod 4 :=
  ((cs.lookup (enc p)).getD 0 : Nat)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem valid : ∀ (i j : Fin 6), i < j →
    let v := cert i.val j.val
    let S := slice i j v.1
    let x := bits v.2.1
    let c := coeff v.2.2
    x ∉ S ∧ (∑ p ∈ S, c p) = 1 ∧ ∀ k, (∑ p ∈ S, c p * bval (p k)) = bval (x k) := by
  decide

end PEqualNP.Outside.L_lib_5262_aux

open PEqualNP.Outside.L_lib_5262_aux in
theorem PEqualNP.Outside.L_lib_5262 : ¬ (let R : Finset (Fin 6 → Bool) := Finset.univ.filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 12, 22, 26, 37, 41, 51, 60, 61, 62, 63} : Finset Nat)); let bit := fun (v : Bool) => if v then (1 : ZMod 4) else 0; ∃ i j : Fin 6, i < j ∧ ∀ flag : Bool, let S := R.filter (fun p => (p i == p j) == flag); ∀ x : Fin 6 → Bool, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4, (∑ p ∈ S, c p) = 1 ∧ ∀ k : Fin 6, (∑ p ∈ S, c p * bit (p k)) = bit (x k)) := by
  rintro ⟨i, j, hij, h⟩
  let v := cert i.val j.val
  obtain ⟨hno, hsum, hcoords⟩ := valid i j hij
  exact hno ((h v.1 (bits v.2.1)).2 ⟨coeff v.2.2, hsum, hcoords⟩)
