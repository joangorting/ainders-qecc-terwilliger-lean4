/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import QECC.FastVerify
import QECC.Certs.Gen20_3658_4.Cert
import QECC.Certs.Gen20_3658_4.YTable

namespace QECC.Certs.Gen20_3658_4.P2
open QECC QECC.Certs.Gen20_3658_4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_2_ok : checkPairAgainstY cert certY 0 2 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_6_ok : checkPairAgainstY cert certY 0 6 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_10_ok : checkPairAgainstY cert certY 0 10 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_14_ok : checkPairAgainstY cert certY 0 14 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_20_ok : checkPairAgainstY cert certY 0 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_1_ok : checkPairAgainstY cert certY 1 1 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_3_ok : checkPairAgainstY cert certY 1 3 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_9_ok : checkPairAgainstY cert certY 1 9 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_15_ok : checkPairAgainstY cert certY 1 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_20_ok : checkPairAgainstY cert certY 1 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_5_ok : checkPairAgainstY cert certY 2 5 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_11_ok : checkPairAgainstY cert certY 2 11 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_17_ok : checkPairAgainstY cert certY 2 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_6_ok : checkPairAgainstY cert certY 3 6 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_12_ok : checkPairAgainstY cert certY 3 12 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_4_4_ok : checkPairAgainstY cert certY 4 4 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_4_9_ok : checkPairAgainstY cert certY 4 9 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_4_15_ok : checkPairAgainstY cert certY 4 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_4_17_ok : checkPairAgainstY cert certY 4 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_5_8_ok : checkPairAgainstY cert certY 5 8 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_5_14_ok : checkPairAgainstY cert certY 5 14 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_6_7_ok : checkPairAgainstY cert certY 6 7 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_6_12_ok : checkPairAgainstY cert certY 6 12 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_6_20_ok : checkPairAgainstY cert certY 6 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_7_8_ok : checkPairAgainstY cert certY 7 8 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_8_11_ok : checkPairAgainstY cert certY 8 11 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_8_14_ok : checkPairAgainstY cert certY 8 14 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_8_17_ok : checkPairAgainstY cert certY 8 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_9_10_ok : checkPairAgainstY cert certY 9 10 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_9_13_ok : checkPairAgainstY cert certY 9 13 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_9_19_ok : checkPairAgainstY cert certY 9 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_9_20_ok : checkPairAgainstY cert certY 9 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_11_ok : checkPairAgainstY cert certY 10 11 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_11_12_ok : checkPairAgainstY cert certY 11 12 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_11_16_ok : checkPairAgainstY cert certY 11 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_12_12_ok : checkPairAgainstY cert certY 12 12 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_12_15_ok : checkPairAgainstY cert certY 12 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_13_18_ok : checkPairAgainstY cert certY 13 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_13_19_ok : checkPairAgainstY cert certY 13 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_18_19_ok : checkPairAgainstY cert certY 18 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_19_20_ok : checkPairAgainstY cert certY 19 20 = true := by decide

end QECC.Certs.Gen20_3658_4.P2
