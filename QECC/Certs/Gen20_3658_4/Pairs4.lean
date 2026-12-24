/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import QECC.FastVerify
import QECC.Certs.Gen20_3658_4.Cert
import QECC.Certs.Gen20_3658_4.YTable

namespace QECC.Certs.Gen20_3658_4.P4
open QECC QECC.Certs.Gen20_3658_4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_3_ok : checkPairAgainstY cert certY 0 3 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_7_ok : checkPairAgainstY cert certY 0 7 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_11_ok : checkPairAgainstY cert certY 0 11 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_16_ok : checkPairAgainstY cert certY 0 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_5_ok : checkPairAgainstY cert certY 1 5 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_11_ok : checkPairAgainstY cert certY 1 11 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_17_ok : checkPairAgainstY cert certY 1 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_6_ok : checkPairAgainstY cert certY 2 6 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_12_ok : checkPairAgainstY cert certY 2 12 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_18_ok : checkPairAgainstY cert certY 2 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_8_ok : checkPairAgainstY cert certY 3 8 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_14_ok : checkPairAgainstY cert certY 3 14 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_4_6_ok : checkPairAgainstY cert certY 4 6 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_4_11_ok : checkPairAgainstY cert certY 4 11 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_4_18_ok : checkPairAgainstY cert certY 4 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_4_19_ok : checkPairAgainstY cert certY 4 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_5_10_ok : checkPairAgainstY cert certY 5 10 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_5_17_ok : checkPairAgainstY cert certY 5 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_6_8_ok : checkPairAgainstY cert certY 6 8 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_6_14_ok : checkPairAgainstY cert certY 6 14 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_6_17_ok : checkPairAgainstY cert certY 6 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_7_12_ok : checkPairAgainstY cert certY 7 12 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_7_18_ok : checkPairAgainstY cert certY 7 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_9_9_ok : checkPairAgainstY cert certY 9 9 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_9_14_ok : checkPairAgainstY cert certY 9 14 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_9_16_ok : checkPairAgainstY cert certY 9 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_20_ok : checkPairAgainstY cert certY 10 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_11_14_ok : checkPairAgainstY cert certY 11 14 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_11_17_ok : checkPairAgainstY cert certY 11 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_11_18_ok : checkPairAgainstY cert certY 11 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_12_17_ok : checkPairAgainstY cert certY 12 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_12_19_ok : checkPairAgainstY cert certY 12 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_13_14_ok : checkPairAgainstY cert certY 13 14 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_13_15_ok : checkPairAgainstY cert certY 13 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_14_15_ok : checkPairAgainstY cert certY 14 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_15_20_ok : checkPairAgainstY cert certY 15 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_17_19_ok : checkPairAgainstY cert certY 17 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_18_18_ok : checkPairAgainstY cert certY 18 18 = true := by decide

end QECC.Certs.Gen20_3658_4.P4
