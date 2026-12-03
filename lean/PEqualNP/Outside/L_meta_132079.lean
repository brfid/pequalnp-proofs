import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_132079
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨GateOp.and, [0, 2]⟩, ⟨GateOp.and, [3, 4]⟩, ⟨GateOp.and, [1, 5]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [5, 7]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.and, [0, 9]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.and, [4, 13]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [16, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_132079

theorem PEqualNP.Outside.L_meta_132079 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (62954226168340608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_132079.witness (by decide +kernel)

