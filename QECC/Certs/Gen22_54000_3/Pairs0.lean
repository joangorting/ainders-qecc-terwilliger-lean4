/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import QECC.FastVerify
import QECC.Certs.Gen22_54000_3.Cert
import QECC.Certs.Gen22_54000_3.YTable

namespace QECC.Certs.Gen22_54000_3.P0
open QECC QECC.Certs.Gen22_54000_3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_0_ok : checkPairAgainstY cert certY 0 0 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_2_ok : checkPairAgainstY cert certY 0 2 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_7_ok : checkPairAgainstY cert certY 0 7 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_12_ok : checkPairAgainstY cert certY 0 12 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_18_ok : checkPairAgainstY cert certY 0 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_9_ok : checkPairAgainstY cert certY 1 9 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_16_ok : checkPairAgainstY cert certY 1 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_6_ok : checkPairAgainstY cert certY 2 6 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_14_ok : checkPairAgainstY cert certY 2 14 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_21_ok : checkPairAgainstY cert certY 2 21 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_4_ok : checkPairAgainstY cert certY 3 4 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_12_ok : checkPairAgainstY cert certY 3 12 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_4_6_ok : checkPairAgainstY cert certY 4 6 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_4_10_ok : checkPairAgainstY cert certY 4 10 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_4_18_ok : checkPairAgainstY cert certY 4 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_5_13_ok : checkPairAgainstY cert certY 5 13 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_5_21_ok : checkPairAgainstY cert certY 5 21 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_6_8_ok : checkPairAgainstY cert certY 6 8 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_6_15_ok : checkPairAgainstY cert certY 6 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_6_19_ok : checkPairAgainstY cert certY 6 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_7_7_ok : checkPairAgainstY cert certY 7 7 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_7_9_ok : checkPairAgainstY cert certY 7 9 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_8_10_ok : checkPairAgainstY cert certY 8 10 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_8_15_ok : checkPairAgainstY cert certY 8 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_8_20_ok : checkPairAgainstY cert certY 8 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_9_14_ok : checkPairAgainstY cert certY 9 14 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_9_16_ok : checkPairAgainstY cert certY 9 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_9_22_ok : checkPairAgainstY cert certY 9 22 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_15_ok : checkPairAgainstY cert certY 10 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_11_13_ok : checkPairAgainstY cert certY 11 13 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_11_15_ok : checkPairAgainstY cert certY 11 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_12_20_ok : checkPairAgainstY cert certY 12 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_14_18_ok : checkPairAgainstY cert certY 14 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_15_15_ok : checkPairAgainstY cert certY 15 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_15_17_ok : checkPairAgainstY cert certY 15 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_20_22_ok : checkPairAgainstY cert certY 20 22 = true := by decide

end QECC.Certs.Gen22_54000_3.P0
