/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import QECC.FastVerify
import QECC.Certs.Pure25_1_10.Cert
import QECC.Certs.Pure25_1_10.YTable

namespace QECC.Certs.Pure25_1_10.P3
open QECC QECC.Certs.Pure25_1_10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_0_ok : checkPairAgainstY cert certY 0 0 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_10_ok : checkPairAgainstY cert certY 0 10 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_11_ok : checkPairAgainstY cert certY 0 11 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_12_ok : checkPairAgainstY cert certY 0 12 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_13_ok : checkPairAgainstY cert certY 0 13 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_15_ok : checkPairAgainstY cert certY 0 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_17_ok : checkPairAgainstY cert certY 0 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_19_ok : checkPairAgainstY cert certY 0 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_21_ok : checkPairAgainstY cert certY 0 21 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_23_ok : checkPairAgainstY cert certY 0 23 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_25_ok : checkPairAgainstY cert certY 0 25 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_11_ok : checkPairAgainstY cert certY 10 11 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_18_ok : checkPairAgainstY cert certY 10 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_11_16_ok : checkPairAgainstY cert certY 11 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_11_24_ok : checkPairAgainstY cert certY 11 24 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_12_12_ok : checkPairAgainstY cert certY 12 12 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_13_17_ok : checkPairAgainstY cert certY 13 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_13_20_ok : checkPairAgainstY cert certY 13 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_14_20_ok : checkPairAgainstY cert certY 14 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_15_15_ok : checkPairAgainstY cert certY 15 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_17_22_ok : checkPairAgainstY cert certY 17 22 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_17_25_ok : checkPairAgainstY cert certY 17 25 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_19_20_ok : checkPairAgainstY cert certY 19 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_19_23_ok : checkPairAgainstY cert certY 19 23 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_20_20_ok : checkPairAgainstY cert certY 20 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_22_24_ok : checkPairAgainstY cert certY 22 24 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_23_24_ok : checkPairAgainstY cert certY 23 24 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_24_25_ok : checkPairAgainstY cert certY 24 25 = true := by decide

end QECC.Certs.Pure25_1_10.P3
