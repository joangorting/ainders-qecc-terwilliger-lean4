/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import QECC.FastVerify
import QECC.Certs.Gen20_3658_4.Cert
import QECC.Certs.Gen20_3658_4.YTable

namespace QECC.Certs.Gen20_3658_4.P3
open QECC QECC.Certs.Gen20_3658_4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_15_ok : checkPairAgainstY cert certY 0 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_7_ok : checkPairAgainstY cert certY 1 7 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_13_ok : checkPairAgainstY cert certY 1 13 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_19_ok : checkPairAgainstY cert certY 1 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_2_ok : checkPairAgainstY cert certY 2 2 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_8_ok : checkPairAgainstY cert certY 2 8 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_14_ok : checkPairAgainstY cert certY 2 14 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_19_ok : checkPairAgainstY cert certY 2 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_4_ok : checkPairAgainstY cert certY 3 4 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_10_ok : checkPairAgainstY cert certY 3 10 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_16_ok : checkPairAgainstY cert certY 3 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_4_5_ok : checkPairAgainstY cert certY 4 5 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_4_10_ok : checkPairAgainstY cert certY 4 10 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_4_16_ok : checkPairAgainstY cert certY 4 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_5_5_ok : checkPairAgainstY cert certY 5 5 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_5_9_ok : checkPairAgainstY cert certY 5 9 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_5_15_ok : checkPairAgainstY cert certY 5 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_6_13_ok : checkPairAgainstY cert certY 6 13 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_6_16_ok : checkPairAgainstY cert certY 6 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_7_11_ok : checkPairAgainstY cert certY 7 11 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_7_16_ok : checkPairAgainstY cert certY 7 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_7_20_ok : checkPairAgainstY cert certY 7 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_8_8_ok : checkPairAgainstY cert certY 8 8 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_8_9_ok : checkPairAgainstY cert certY 8 9 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_8_16_ok : checkPairAgainstY cert certY 8 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_8_19_ok : checkPairAgainstY cert certY 8 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_13_ok : checkPairAgainstY cert certY 10 13 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_16_ok : checkPairAgainstY cert certY 10 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_18_ok : checkPairAgainstY cert certY 10 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_11_15_ok : checkPairAgainstY cert certY 11 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_12_16_ok : checkPairAgainstY cert certY 12 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_12_20_ok : checkPairAgainstY cert certY 12 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_14_16_ok : checkPairAgainstY cert certY 14 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_15_15_ok : checkPairAgainstY cert certY 15 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_16_16_ok : checkPairAgainstY cert certY 16 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_19_19_ok : checkPairAgainstY cert certY 19 19 = true := by decide

end QECC.Certs.Gen20_3658_4.P3
