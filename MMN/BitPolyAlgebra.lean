/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.BitPolyCore
import MMN.AdaptiveBitRecursion

namespace MMN.RandomizedQuartic
namespace BitPolyAlgebra

/-! ## Bounded recursion of the adaptive reduction loop -/

/-- The base case of the adaptive loop belongs to `BitPoly`. -/
theorem baseWords_bitPoly : BitPoly AdaptiveBits.baseWords := by
  have hruler : BitPoly (fun v : Fin 5 → List Bool =>
      List.replicate (AdaptiveBits.stateWidth (v 0).length) true) :=
    BitPoly.polyRuler 5 3 (BitPoly.proj (m := 5) 0)
  refine (BitPoly.take hruler (BitPoly.proj (m := 5) 4)).of_eq fun v => ?_
  simp [AdaptiveBits.baseWords, List.length_replicate]

private theorem wordLoop_eq_recBits (clock : List Bool) (v : Fin 5 → List Bool) :
    recBits AdaptiveBits.baseWords AdaptiveBits.stepWords AdaptiveBits.stepWords clock v =
      AdaptiveBits.wordLoop clock v := by
  induction clock with
  | nil => rfl
  | cons bit clock ih =>
    cases bit <;>
      change AdaptiveBits.stepWords (Fin.cons clock (Fin.cons
        (recBits AdaptiveBits.baseWords AdaptiveBits.stepWords AdaptiveBits.stepWords clock v) v)) = _
    all_goals rw [ih, AdaptiveBits.wordLoop_cons]

/-- Bounded recursion gives the adaptive loop in `BitPoly` from its step function. -/
theorem wordLoop_bitPoly (hstep : BitPoly AdaptiveBits.stepWords) :
    BitPoly (fun v : Fin 6 → List Bool => AdaptiveBits.wordLoop (v 0) (Fin.tail v)) := by
  have hmem : BitPoly (fun v : Fin 6 → List Bool =>
      recBits AdaptiveBits.baseWords AdaptiveBits.stepWords AdaptiveBits.stepWords
        (v 0) (Fin.tail v)) := by
    apply BitPoly.boundedRec 5 3 baseWords_bitPoly hstep hstep
    intro clock v
    rw [wordLoop_eq_recBits]
    have h0 : (v 0).length ≤ tupleLen v := length_le_tupleLen v 0
    exact (AdaptiveBits.wordLoop_length_le clock v).trans
      (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (by omega) 3))
  exact hmem.of_eq fun v => wordLoop_eq_recBits (v 0) (Fin.tail v)

end BitPolyAlgebra
end MMN.RandomizedQuartic
