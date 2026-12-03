import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

namespace PEqualNP.Outside.L_meta_131966
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨GateOp.and, [1, 3]⟩, ⟨GateOp.and, [0, 4]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.and, [5, 10]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.and, [8, 12]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.or, [9, 16]⟩, ⟨GateOp.or, [14, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_131966

theorem PEqualNP.Outside.L_meta_131966 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15626911199923260416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay PEqualNP.Outside.L_meta_131966.witness (by decide +kernel)

