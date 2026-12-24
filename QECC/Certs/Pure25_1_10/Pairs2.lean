/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import QECC.FastVerify
import QECC.Certs.Pure25_1_10.Cert
import QECC.Certs.Pure25_1_10.YTable

namespace QECC.Certs.Pure25_1_10.P2
open QECC QECC.Certs.Pure25_1_10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_14_ok : checkPairAgainstY cert certY 0 14 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_16_ok : checkPairAgainstY cert certY 0 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_18_ok : checkPairAgainstY cert certY 0 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_20_ok : checkPairAgainstY cert certY 0 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_22_ok : checkPairAgainstY cert certY 0 22 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_0_24_ok : checkPairAgainstY cert certY 0 24 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_20_ok : checkPairAgainstY cert certY 10 20 = true := by decide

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
lemma pair_12_18_ok : checkPairAgainstY cert certY 12 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_13_22_ok : checkPairAgainstY cert certY 13 22 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_14_15_ok : checkPairAgainstY cert certY 14 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_16_22_ok : checkPairAgainstY cert certY 16 22 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_17_20_ok : checkPairAgainstY cert certY 17 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_17_24_ok : checkPairAgainstY cert certY 17 24 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_18_18_ok : checkPairAgainstY cert certY 18 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_18_20_ok : checkPairAgainstY cert certY 18 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_18_24_ok : checkPairAgainstY cert certY 18 24 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_18_25_ok : checkPairAgainstY cert certY 18 25 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_19_22_ok : checkPairAgainstY cert certY 19 22 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_24_24_ok : checkPairAgainstY cert certY 24 24 = true := by decide

end QECC.Certs.Pure25_1_10.P2
