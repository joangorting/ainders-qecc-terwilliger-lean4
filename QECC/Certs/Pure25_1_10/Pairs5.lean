/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import QECC.FastVerify
import QECC.Certs.Pure25_1_10.Cert
import QECC.Certs.Pure25_1_10.YTable

namespace QECC.Certs.Pure25_1_10.P5
open QECC QECC.Certs.Pure25_1_10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_13_ok : checkPairAgainstY cert certY 10 13 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_17_ok : checkPairAgainstY cert certY 10 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_11_22_ok : checkPairAgainstY cert certY 11 22 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_11_25_ok : checkPairAgainstY cert certY 11 25 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_12_19_ok : checkPairAgainstY cert certY 12 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_13_16_ok : checkPairAgainstY cert certY 13 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_15_18_ok : checkPairAgainstY cert certY 15 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_15_20_ok : checkPairAgainstY cert certY 15 20 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_15_21_ok : checkPairAgainstY cert certY 15 21 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_15_24_ok : checkPairAgainstY cert certY 15 24 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_16_17_ok : checkPairAgainstY cert certY 16 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_16_18_ok : checkPairAgainstY cert certY 16 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_18_23_ok : checkPairAgainstY cert certY 18 23 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_19_24_ok : checkPairAgainstY cert certY 19 24 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_20_21_ok : checkPairAgainstY cert certY 20 21 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_20_25_ok : checkPairAgainstY cert certY 20 25 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_22_23_ok : checkPairAgainstY cert certY 22 23 = true := by decide

end QECC.Certs.Pure25_1_10.P5
