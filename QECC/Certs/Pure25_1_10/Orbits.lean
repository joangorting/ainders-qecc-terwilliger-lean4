/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import QECC.FastVerify
import QECC.Certs.Pure25_1_10.Cert
import QECC.Certs.Pure25_1_10.YTable

namespace QECC.Certs.Pure25_1_10
open QECC

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_0_ok : checkOrbitsFromYForW1 cert certY 0 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_1_ok : checkOrbitsFromYForW1 cert certY 1 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_2_ok : checkOrbitsFromYForW1 cert certY 2 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_3_ok : checkOrbitsFromYForW1 cert certY 3 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_4_ok : checkOrbitsFromYForW1 cert certY 4 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_5_ok : checkOrbitsFromYForW1 cert certY 5 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_6_ok : checkOrbitsFromYForW1 cert certY 6 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_7_ok : checkOrbitsFromYForW1 cert certY 7 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_8_ok : checkOrbitsFromYForW1 cert certY 8 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_9_ok : checkOrbitsFromYForW1 cert certY 9 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_10_ok : checkOrbitsFromYForW1 cert certY 10 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_11_ok : checkOrbitsFromYForW1 cert certY 11 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_12_ok : checkOrbitsFromYForW1 cert certY 12 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_13_ok : checkOrbitsFromYForW1 cert certY 13 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_14_ok : checkOrbitsFromYForW1 cert certY 14 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_15_ok : checkOrbitsFromYForW1 cert certY 15 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_16_ok : checkOrbitsFromYForW1 cert certY 16 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_17_ok : checkOrbitsFromYForW1 cert certY 17 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_18_ok : checkOrbitsFromYForW1 cert certY 18 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_19_ok : checkOrbitsFromYForW1 cert certY 19 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_20_ok : checkOrbitsFromYForW1 cert certY 20 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_21_ok : checkOrbitsFromYForW1 cert certY 21 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_22_ok : checkOrbitsFromYForW1 cert certY 22 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_23_ok : checkOrbitsFromYForW1 cert certY 23 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_24_ok : checkOrbitsFromYForW1 cert certY 24 = true := by decide
set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
lemma orbitY_25_ok : checkOrbitsFromYForW1 cert certY 25 = true := by decide

lemma cert_orbitsY_ok : ∀ w1 : Nat, w1 ≤ cert.n → checkOrbitsFromYForW1 cert certY w1 = true := by
  intro w1 hw1
  match w1 with
  | 0 => exact orbitY_0_ok
  | 1 => exact orbitY_1_ok
  | 2 => exact orbitY_2_ok
  | 3 => exact orbitY_3_ok
  | 4 => exact orbitY_4_ok
  | 5 => exact orbitY_5_ok
  | 6 => exact orbitY_6_ok
  | 7 => exact orbitY_7_ok
  | 8 => exact orbitY_8_ok
  | 9 => exact orbitY_9_ok
  | 10 => exact orbitY_10_ok
  | 11 => exact orbitY_11_ok
  | 12 => exact orbitY_12_ok
  | 13 => exact orbitY_13_ok
  | 14 => exact orbitY_14_ok
  | 15 => exact orbitY_15_ok
  | 16 => exact orbitY_16_ok
  | 17 => exact orbitY_17_ok
  | 18 => exact orbitY_18_ok
  | 19 => exact orbitY_19_ok
  | 20 => exact orbitY_20_ok
  | 21 => exact orbitY_21_ok
  | 22 => exact orbitY_22_ok
  | 23 => exact orbitY_23_ok
  | 24 => exact orbitY_24_ok
  | 25 => exact orbitY_25_ok
  | _ + 26 => dsimp [cert] at hw1; omega

end QECC.Certs.Pure25_1_10
