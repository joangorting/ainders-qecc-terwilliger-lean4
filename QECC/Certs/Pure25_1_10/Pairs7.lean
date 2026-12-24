/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import QECC.FastVerify
import QECC.Certs.Pure25_1_10.Cert
import QECC.Certs.Pure25_1_10.YTable

namespace QECC.Certs.Pure25_1_10.P7
open QECC QECC.Certs.Pure25_1_10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_15_ok : checkPairAgainstY cert certY 10 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_19_ok : checkPairAgainstY cert certY 10 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_10_21_ok : checkPairAgainstY cert certY 10 21 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_12_15_ok : checkPairAgainstY cert certY 12 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_12_17_ok : checkPairAgainstY cert certY 12 17 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_13_15_ok : checkPairAgainstY cert certY 13 15 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_13_25_ok : checkPairAgainstY cert certY 13 25 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_14_24_ok : checkPairAgainstY cert certY 14 24 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_15_16_ok : checkPairAgainstY cert certY 15 16 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_15_19_ok : checkPairAgainstY cert certY 15 19 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_15_22_ok : checkPairAgainstY cert certY 15 22 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_16_23_ok : checkPairAgainstY cert certY 16 23 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_16_24_ok : checkPairAgainstY cert certY 16 24 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_17_18_ok : checkPairAgainstY cert certY 17 18 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_20_22_ok : checkPairAgainstY cert certY 20 22 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_21_22_ok : checkPairAgainstY cert certY 21 22 = true := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
lemma pair_21_25_ok : checkPairAgainstY cert certY 21 25 = true := by decide

end QECC.Certs.Pure25_1_10.P7
