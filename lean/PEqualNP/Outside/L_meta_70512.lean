import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70512 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16166114 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨
    [⟨.not, [6]⟩,
     ⟨.and, [0, 10]⟩,
     ⟨.and, [3, 6]⟩,
     ⟨.and, [2, 7]⟩,
     ⟨.and, [1, 8]⟩,
     ⟨.or, [9, 11]⟩,
     ⟨.or, [12, 13]⟩,
     ⟨.or, [14, 15]⟩,
     ⟨.or, [16, 17]⟩,
     ⟨.not, [18]⟩], 19⟩
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
