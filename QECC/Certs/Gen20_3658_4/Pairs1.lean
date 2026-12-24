/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import QECC.FastVerify
import QECC.Certs.Gen20_3658_4.Cert
import QECC.Certs.Gen20_3658_4.YTable

namespace QECC.Certs.Gen20_3658_4.P1
open QECC QECC.Certs.Gen20_3658_4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_5_ok : checkPairAgainstY cert certY 0 5 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_9_ok : checkPairAgainstY cert certY 0 9 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_13_ok : checkPairAgainstY cert certY 0 13 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_19_ok : checkPairAgainstY cert certY 0 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_2_ok : checkPairAgainstY cert certY 1 2 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_6_ok : checkPairAgainstY cert certY 1 6 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_12_ok : checkPairAgainstY cert certY 1 12 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_18_ok : checkPairAgainstY cert certY 1 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_7_ok : checkPairAgainstY cert certY 2 7 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_13_ok : checkPairAgainstY cert certY 2 13 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_3_ok : checkPairAgainstY cert certY 3 3 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_9_ok : checkPairAgainstY cert certY 3 9 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_15_ok : checkPairAgainstY cert certY 3 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_4_13_ok : checkPairAgainstY cert certY 4 13 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_5_12_ok : checkPairAgainstY cert certY 5 12 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_5_20_ok : checkPairAgainstY cert certY 5 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_6_9_ok : checkPairAgainstY cert certY 6 9 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_6_19_ok : checkPairAgainstY cert certY 6 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_7_7_ok : checkPairAgainstY cert certY 7 7 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_7_10_ok : checkPairAgainstY cert certY 7 10 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_7_14_ok : checkPairAgainstY cert certY 7 14 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_7_19_ok : checkPairAgainstY cert certY 7 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_8_10_ok : checkPairAgainstY cert certY 8 10 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_8_13_ok : checkPairAgainstY cert certY 8 13 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_8_18_ok : checkPairAgainstY cert certY 8 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_8_20_ok : checkPairAgainstY cert certY 8 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_9_12_ok : checkPairAgainstY cert certY 9 12 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_10_ok : checkPairAgainstY cert certY 10 10 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_11_19_ok : checkPairAgainstY cert certY 11 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_13_16_ok : checkPairAgainstY cert certY 13 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_14_14_ok : checkPairAgainstY cert certY 14 14 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_14_19_ok : checkPairAgainstY cert certY 14 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_15_16_ok : checkPairAgainstY cert certY 15 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_15_17_ok : checkPairAgainstY cert certY 15 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_16_18_ok : checkPairAgainstY cert certY 16 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_16_19_ok : checkPairAgainstY cert certY 16 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_16_20_ok : checkPairAgainstY cert certY 16 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_17_20_ok : checkPairAgainstY cert certY 17 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_20_20_ok : checkPairAgainstY cert certY 20 20 = true := by decide

end QECC.Certs.Gen20_3658_4.P1
