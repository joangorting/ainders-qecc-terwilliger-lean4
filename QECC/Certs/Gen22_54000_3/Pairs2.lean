/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import QECC.FastVerify
import QECC.Certs.Gen22_54000_3.Cert
import QECC.Certs.Gen22_54000_3.YTable

namespace QECC.Certs.Gen22_54000_3.P2
open QECC QECC.Certs.Gen22_54000_3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_13_ok : checkPairAgainstY cert certY 1 13 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_21_ok : checkPairAgainstY cert certY 1 21 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_3_ok : checkPairAgainstY cert certY 2 3 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_11_ok : checkPairAgainstY cert certY 2 11 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_19_ok : checkPairAgainstY cert certY 2 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_3_ok : checkPairAgainstY cert certY 3 3 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_5_ok : checkPairAgainstY cert certY 3 5 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_13_ok : checkPairAgainstY cert certY 3 13 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_20_ok : checkPairAgainstY cert certY 3 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_4_14_ok : checkPairAgainstY cert certY 4 14 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_5_7_ok : checkPairAgainstY cert certY 5 7 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_5_15_ok : checkPairAgainstY cert certY 5 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_6_7_ok : checkPairAgainstY cert certY 6 7 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_6_13_ok : checkPairAgainstY cert certY 6 13 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_7_8_ok : checkPairAgainstY cert certY 7 8 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_7_10_ok : checkPairAgainstY cert certY 7 10 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_7_16_ok : checkPairAgainstY cert certY 7 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_7_19_ok : checkPairAgainstY cert certY 7 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_8_9_ok : checkPairAgainstY cert certY 8 9 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_9_12_ok : checkPairAgainstY cert certY 9 12 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_10_ok : checkPairAgainstY cert certY 10 10 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_11_ok : checkPairAgainstY cert certY 10 11 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_16_ok : checkPairAgainstY cert certY 10 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_18_ok : checkPairAgainstY cert certY 10 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_11_18_ok : checkPairAgainstY cert certY 11 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_14_16_ok : checkPairAgainstY cert certY 14 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_14_22_ok : checkPairAgainstY cert certY 14 22 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_16_16_ok : checkPairAgainstY cert certY 16 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_16_18_ok : checkPairAgainstY cert certY 16 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_17_22_ok : checkPairAgainstY cert certY 17 22 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_19_22_ok : checkPairAgainstY cert certY 19 22 = true := by decide

end QECC.Certs.Gen22_54000_3.P2
