/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import QECC.FastVerify
import QECC.Certs.Gen22_54000_3.Cert
import QECC.Certs.Gen22_54000_3.YTable

namespace QECC.Certs.Gen22_54000_3.P3
open QECC QECC.Certs.Gen22_54000_3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_4_ok : checkPairAgainstY cert certY 1 4 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_7_ok : checkPairAgainstY cert certY 1 7 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_1_14_ok : checkPairAgainstY cert certY 1 14 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_8_ok : checkPairAgainstY cert certY 2 8 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_16_ok : checkPairAgainstY cert certY 2 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_2_22_ok : checkPairAgainstY cert certY 2 22 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_7_ok : checkPairAgainstY cert certY 3 7 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_15_ok : checkPairAgainstY cert certY 3 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_3_22_ok : checkPairAgainstY cert certY 3 22 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_4_13_ok : checkPairAgainstY cert certY 4 13 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_5_10_ok : checkPairAgainstY cert certY 5 10 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_5_19_ok : checkPairAgainstY cert certY 5 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_6_10_ok : checkPairAgainstY cert certY 6 10 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_6_17_ok : checkPairAgainstY cert certY 6 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_7_15_ok : checkPairAgainstY cert certY 7 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_7_18_ok : checkPairAgainstY cert certY 7 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_7_21_ok : checkPairAgainstY cert certY 7 21 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_8_12_ok : checkPairAgainstY cert certY 8 12 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_8_16_ok : checkPairAgainstY cert certY 8 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_8_22_ok : checkPairAgainstY cert certY 8 22 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_13_ok : checkPairAgainstY cert certY 10 13 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_11_22_ok : checkPairAgainstY cert certY 11 22 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_12_15_ok : checkPairAgainstY cert certY 12 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_12_18_ok : checkPairAgainstY cert certY 12 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_13_13_ok : checkPairAgainstY cert certY 13 13 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_13_15_ok : checkPairAgainstY cert certY 13 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_13_19_ok : checkPairAgainstY cert certY 13 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_16_21_ok : checkPairAgainstY cert certY 16 21 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_16_22_ok : checkPairAgainstY cert certY 16 22 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_18_19_ok : checkPairAgainstY cert certY 18 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_20_20_ok : checkPairAgainstY cert certY 20 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_20_21_ok : checkPairAgainstY cert certY 20 21 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_21_22_ok : checkPairAgainstY cert certY 21 22 = true := by decide

end QECC.Certs.Gen22_54000_3.P3
