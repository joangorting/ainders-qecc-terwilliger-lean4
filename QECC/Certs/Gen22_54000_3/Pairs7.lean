/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import QECC.FastVerify
import QECC.Certs.Gen22_54000_3.Cert
import QECC.Certs.Gen22_54000_3.YTable

namespace QECC.Certs.Gen22_54000_3.P7
open QECC QECC.Certs.Gen22_54000_3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_6_ok : checkPairAgainstY cert certY 0 6 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_11_ok : checkPairAgainstY cert certY 0 11 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_17_ok : checkPairAgainstY cert certY 0 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_11_ok : checkPairAgainstY cert certY 1 11 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_19_ok : checkPairAgainstY cert certY 1 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_5_ok : checkPairAgainstY cert certY 2 5 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_13_ok : checkPairAgainstY cert certY 2 13 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_8_ok : checkPairAgainstY cert certY 3 8 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_16_ok : checkPairAgainstY cert certY 3 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_4_12_ok : checkPairAgainstY cert certY 4 12 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_4_20_ok : checkPairAgainstY cert certY 4 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_5_8_ok : checkPairAgainstY cert certY 5 8 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_5_16_ok : checkPairAgainstY cert certY 5 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_5_20_ok : checkPairAgainstY cert certY 5 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_5_22_ok : checkPairAgainstY cert certY 5 22 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_6_11_ok : checkPairAgainstY cert certY 6 11 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_7_22_ok : checkPairAgainstY cert certY 7 22 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_8_8_ok : checkPairAgainstY cert certY 8 8 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_8_17_ok : checkPairAgainstY cert certY 8 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_8_21_ok : checkPairAgainstY cert certY 8 21 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_9_13_ok : checkPairAgainstY cert certY 9 13 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_9_17_ok : checkPairAgainstY cert certY 9 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_9_20_ok : checkPairAgainstY cert certY 9 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_9_21_ok : checkPairAgainstY cert certY 9 21 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_11_14_ok : checkPairAgainstY cert certY 11 14 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_11_16_ok : checkPairAgainstY cert certY 11 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_11_20_ok : checkPairAgainstY cert certY 11 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_12_12_ok : checkPairAgainstY cert certY 12 12 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_13_14_ok : checkPairAgainstY cert certY 13 14 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_13_16_ok : checkPairAgainstY cert certY 13 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_13_18_ok : checkPairAgainstY cert certY 13 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_15_21_ok : checkPairAgainstY cert certY 15 21 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_16_20_ok : checkPairAgainstY cert certY 16 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_18_21_ok : checkPairAgainstY cert certY 18 21 = true := by decide

end QECC.Certs.Gen22_54000_3.P7
