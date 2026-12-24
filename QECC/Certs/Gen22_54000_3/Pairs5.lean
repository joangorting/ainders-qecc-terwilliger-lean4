/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import QECC.FastVerify
import QECC.Certs.Gen22_54000_3.Cert
import QECC.Certs.Gen22_54000_3.YTable

namespace QECC.Certs.Gen22_54000_3.P5
open QECC QECC.Certs.Gen22_54000_3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_15_ok : checkPairAgainstY cert certY 0 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_21_ok : checkPairAgainstY cert certY 0 21 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_1_ok : checkPairAgainstY cert certY 1 1 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_3_ok : checkPairAgainstY cert certY 1 3 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_6_ok : checkPairAgainstY cert certY 1 6 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_12_ok : checkPairAgainstY cert certY 1 12 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_20_ok : checkPairAgainstY cert certY 1 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_9_ok : checkPairAgainstY cert certY 2 9 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_17_ok : checkPairAgainstY cert certY 2 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_10_ok : checkPairAgainstY cert certY 3 10 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_18_ok : checkPairAgainstY cert certY 3 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_4_5_ok : checkPairAgainstY cert certY 4 5 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_4_9_ok : checkPairAgainstY cert certY 4 9 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_4_17_ok : checkPairAgainstY cert certY 4 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_5_5_ok : checkPairAgainstY cert certY 5 5 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_5_12_ok : checkPairAgainstY cert certY 5 12 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_6_9_ok : checkPairAgainstY cert certY 6 9 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_6_22_ok : checkPairAgainstY cert certY 6 22 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_7_11_ok : checkPairAgainstY cert certY 7 11 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_8_18_ok : checkPairAgainstY cert certY 8 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_9_9_ok : checkPairAgainstY cert certY 9 9 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_19_ok : checkPairAgainstY cert certY 10 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_21_ok : checkPairAgainstY cert certY 10 21 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_11_12_ok : checkPairAgainstY cert certY 11 12 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_11_17_ok : checkPairAgainstY cert certY 11 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_12_13_ok : checkPairAgainstY cert certY 12 13 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_12_17_ok : checkPairAgainstY cert certY 12 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_12_19_ok : checkPairAgainstY cert certY 12 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_12_21_ok : checkPairAgainstY cert certY 12 21 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_12_22_ok : checkPairAgainstY cert certY 12 22 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_14_15_ok : checkPairAgainstY cert certY 14 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_14_20_ok : checkPairAgainstY cert certY 14 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_14_21_ok : checkPairAgainstY cert certY 14 21 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_18_20_ok : checkPairAgainstY cert certY 18 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_19_19_ok : checkPairAgainstY cert certY 19 19 = true := by decide

end QECC.Certs.Gen22_54000_3.P5
