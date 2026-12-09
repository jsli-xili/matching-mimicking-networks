/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import MMN.RandomizedInitialization
import MMN.ReductionStepAlignment
import MMN.RandomizedRestoration

/-! # Randomized construction: machine realization

Polynomial-time initialization, reduction and restoration implement the
randomized construction on a finite-alphabet machine.
-/

namespace MMN.RandomizedQuartic
namespace RandomizedMachine

open BitPolyAlgebra

theorem stepWords_bitPoly : BitPoly AdaptiveBits.stepWords :=
  BitPolyStepEngines.stepWordsImpl_bitPoly.of_eq ReductionStepAlignment.stepWordsImpl_eq

theorem randomizedEndpoint : RandomizedEndpoint :=
  RandomizedRestoration.randomizedEndpoint_of_two_stages
    RandomizedInitialization.initBitStage_bitPoly
    stepWords_bitPoly

theorem randomizedMachineRealization : RandomizedMachineRealization :=
  randomizedEndpoint_iff_machineRealization.mp randomizedEndpoint

end RandomizedMachine
end MMN.RandomizedQuartic
