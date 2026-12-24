/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import QECC.FastVerify
import QECC.Certs.Gen20_3658_4.Cert
import QECC.Certs.Gen20_3658_4.YTable

namespace QECC.Certs.Gen20_3658_4.P0
open QECC QECC.Certs.Gen20_3658_4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_0_ok : checkPairAgainstY cert certY 0 0 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_1_ok : checkPairAgainstY cert certY 0 1 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_4_ok : checkPairAgainstY cert certY 0 4 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_8_ok : checkPairAgainstY cert certY 0 8 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_12_ok : checkPairAgainstY cert certY 0 12 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_18_ok : checkPairAgainstY cert certY 0 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_4_ok : checkPairAgainstY cert certY 1 4 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_10_ok : checkPairAgainstY cert certY 1 10 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_16_ok : checkPairAgainstY cert certY 1 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_4_ok : checkPairAgainstY cert certY 2 4 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_10_ok : checkPairAgainstY cert certY 2 10 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_16_ok : checkPairAgainstY cert certY 2 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_5_ok : checkPairAgainstY cert certY 3 5 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_11_ok : checkPairAgainstY cert certY 3 11 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_17_ok : checkPairAgainstY cert certY 3 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_19_ok : checkPairAgainstY cert certY 3 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_20_ok : checkPairAgainstY cert certY 3 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_4_7_ok : checkPairAgainstY cert certY 4 7 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_4_12_ok : checkPairAgainstY cert certY 4 12 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_5_6_ok : checkPairAgainstY cert certY 5 6 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_5_11_ok : checkPairAgainstY cert certY 5 11 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_5_18_ok : checkPairAgainstY cert certY 5 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_6_10_ok : checkPairAgainstY cert certY 6 10 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_6_15_ok : checkPairAgainstY cert certY 6 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_6_18_ok : checkPairAgainstY cert certY 6 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_7_13_ok : checkPairAgainstY cert certY 7 13 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_7_15_ok : checkPairAgainstY cert certY 7 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_7_17_ok : checkPairAgainstY cert certY 7 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_9_15_ok : checkPairAgainstY cert certY 9 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_9_17_ok : checkPairAgainstY cert certY 9 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_14_ok : checkPairAgainstY cert certY 10 14 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_17_ok : checkPairAgainstY cert certY 10 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_19_ok : checkPairAgainstY cert certY 10 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_12_14_ok : checkPairAgainstY cert certY 12 14 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_13_13_ok : checkPairAgainstY cert certY 13 13 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_13_17_ok : checkPairAgainstY cert certY 13 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_13_20_ok : checkPairAgainstY cert certY 13 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_14_17_ok : checkPairAgainstY cert certY 14 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_15_18_ok : checkPairAgainstY cert certY 15 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_16_17_ok : checkPairAgainstY cert certY 16 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_17_17_ok : checkPairAgainstY cert certY 17 17 = true := by decide

end QECC.Certs.Gen20_3658_4.P0
