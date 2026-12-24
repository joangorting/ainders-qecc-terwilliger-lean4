/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import QECC.FastVerify
import QECC.Certs.Pure25_1_10.Cert
import QECC.Certs.Pure25_1_10.YTable

namespace QECC.Certs.Pure25_1_10.P0
open QECC QECC.Certs.Pure25_1_10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_10_ok : checkPairAgainstY cert certY 10 10 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_12_ok : checkPairAgainstY cert certY 10 12 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_16_ok : checkPairAgainstY cert certY 10 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_22_ok : checkPairAgainstY cert certY 10 22 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_24_ok : checkPairAgainstY cert certY 10 24 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_25_ok : checkPairAgainstY cert certY 10 25 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_11_15_ok : checkPairAgainstY cert certY 11 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_11_21_ok : checkPairAgainstY cert certY 11 21 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_12_14_ok : checkPairAgainstY cert certY 12 14 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_12_20_ok : checkPairAgainstY cert certY 12 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_12_23_ok : checkPairAgainstY cert certY 12 23 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_14_19_ok : checkPairAgainstY cert certY 14 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_16_19_ok : checkPairAgainstY cert certY 16 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_16_25_ok : checkPairAgainstY cert certY 16 25 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_17_17_ok : checkPairAgainstY cert certY 17 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_17_19_ok : checkPairAgainstY cert certY 17 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_22_22_ok : checkPairAgainstY cert certY 22 22 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_25_25_ok : checkPairAgainstY cert certY 25 25 = true := by decide

end QECC.Certs.Pure25_1_10.P0
