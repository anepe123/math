module

public import PeelingRinds.Candidates
public import Mathlib.Tactic.IntervalCases

/-!
# Finite certificates, 8 through 36

In each row the fields of the test are n, exclusive bound on the
left endpoint, candidate loss, left lower bound and right lower bound.
The checker verifies all five inputs. Success certifies optimality
and uniqueness up to reversing and relabelling the entire word.

The expensive reductions run sequentially to moderate peak memory.
-/

@[expose] public section

namespace Rinds

section Certificates

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem best8 : UniqueBest 8 (candidate 8) :=
  checked_case ⟨8, 5, 1164, 562, 562⟩ (by decide +kernel)

theorem best9 : UniqueBest 9 (candidate 9) :=
  checked_case ⟨9, 6, 4055, 3112, 833⟩ (by decide +kernel)

theorem best10 : UniqueBest 10 (candidate 10) :=
  checked_case ⟨10, 6, 10140, 4980, 4980⟩ (by decide +kernel)

theorem best11 : UniqueBest 11 (candidate 11) :=
  checked_case ⟨11, 6, 35609, 27584, 7573⟩ (by decide +kernel)

theorem best12 : UniqueBest 12 (candidate 12) :=
  checked_case ⟨12, 7, 89782, 44529, 44529⟩ (by decide +kernel)

theorem best13 : UniqueBest 13 (candidate 13) :=
  checked_case ⟨13, 7, 316513, 245786, 68949⟩ (by decide +kernel)

theorem best14 : UniqueBest 14 (candidate 14) :=
  checked_case ⟨14, 8, 803040, 400104, 400104⟩ (by decide +kernel)

theorem best15 : UniqueBest 15 (candidate 15) :=
  checked_case ⟨15, 8, 2837074, 2201672, 628496⟩ (by decide +kernel)

theorem best16 : UniqueBest 16 (candidate 16) :=
  checked_case ⟨16, 9, 7233796, 3611408, 3611408⟩ (by decide +kernel)

theorem best17 : UniqueBest 17 (candidate 17) :=
  checked_case ⟨17, 9, 25589983, 19822980, 5740283⟩ (by decide +kernel)

theorem best18 : UniqueBest 18 (candidate 18) :=
  checked_case ⟨18, 10, 65511372, 32734456, 32734456⟩ (by decide +kernel)

theorem best19 : UniqueBest 19 (candidate 19) :=
  checked_case ⟨19, 10, 231951432, 179303266, 52544854⟩ (by decide +kernel)

theorem best20 : UniqueBest 20 (candidate 20) :=
  checked_case ⟨20, 11, 595799944, 297817890, 297817890⟩ (by decide +kernel)

theorem best21 : UniqueBest 21 (candidate 21) :=
  checked_case ⟨21, 11, 2110788274, 1628364104, 482024472⟩ (by decide +kernel)

theorem best22 : UniqueBest 22 (candidate 22) :=
  checked_case ⟨22, 12, 5437261478, 2718313123, 2718313123⟩ (by decide +kernel)

theorem best23 : UniqueBest 23 (candidate 23) :=
  checked_case ⟨23, 12, 19271618375, 14839335119, 4430735112⟩ (by decide +kernel)

theorem best24 : UniqueBest 24 (candidate 24) :=
  checked_case ⟨24, 13, 49763422420, 24880480682, 24880480682⟩ (by decide +kernel)

theorem best25 : UniqueBest 25 (candidate 25) :=
  checked_case ⟨25, 13, 176439581137, 135633109786, 40800466883⟩ (by decide +kernel)

theorem best26 : UniqueBest 26 (candidate 26) :=
  checked_case ⟨26, 14, 456566877988, 228278665054, 228278665054⟩ (by decide +kernel)

theorem best27 : UniqueBest 27 (candidate 27) :=
  checked_case ⟨27, 14, 1619222468522, 1242880114012, 376319033910⟩ (by decide +kernel)

theorem best28 : UniqueBest 28 (candidate 28) :=
  checked_case ⟨28, 15, 4197758659588, 2098860783134, 2098860783134⟩ (by decide +kernel)

theorem best29 : UniqueBest 29 (candidate 29) :=
  checked_case ⟨29, 15, 14890646832182, 11414579343708, 3475976791366⟩ (by decide +kernel)

theorem best30 : UniqueBest 30 (candidate 30) :=
  checked_case ⟨30, 16, 38666370403088, 19333113051096, 19333113051096⟩ (by decide +kernel)

theorem best31 : UniqueBest 31 (candidate 31) :=
  checked_case ⟨31, 16, 137185142067572, 105036008606086, 32148780271968⟩ (by decide +kernel)

theorem best32 : UniqueBest 32 (candidate 32) :=
  checked_case ⟨32, 17, 356744885824868, 178372161873364, 178372161873364⟩ (by decide +kernel)

theorem best33 : UniqueBest 33 (candidate 33) :=
  checked_case ⟨33, 17, 1265751820645955, 968059967310028, 297690461994079⟩ (by decide +kernel)

theorem best34 : UniqueBest 34 (candidate 34) :=
  checked_case ⟨34, 18, 3296191090038764, 1648094449010272, 1648094449010272⟩ (by decide +kernel)

theorem best35 : UniqueBest 35 (candidate 35) :=
  checked_case ⟨35, 18, 11693673308535290, 8934162313258280, 2759505561243190⟩ (by decide +kernel)

theorem best36 : UniqueBest 36 (candidate 36) :=
  checked_case ⟨36, 19, 30495085238678824, 15247538285929182, 15247538285929182⟩ (by decide +kernel)

end Certificates

theorem finite_optima {n : ℕ} (lo : 8 ≤ n) (hi : n ≤ 36) :
    UniqueBest n (candidate n) := by
  interval_cases n
  · exact best8
  · exact best9
  · exact best10
  · exact best11
  · exact best12
  · exact best13
  · exact best14
  · exact best15
  · exact best16
  · exact best17
  · exact best18
  · exact best19
  · exact best20
  · exact best21
  · exact best22
  · exact best23
  · exact best24
  · exact best25
  · exact best26
  · exact best27
  · exact best28
  · exact best29
  · exact best30
  · exact best31
  · exact best32
  · exact best33
  · exact best34
  · exact best35
  · exact best36

theorem unique33 : UniqueBest 33 witness33 := best33
theorem unique35 : UniqueBest 35 (variant 3 35) := best35
theorem unique36 : UniqueBest 36 double36 := best36

end Rinds
