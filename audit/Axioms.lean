module

import Solution

/-! The three proved statements use only the three axioms `comparator.json` permits. -/

/-- info: 'Kac.lintegral_returnTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kac.lintegral_returnTime

/--
info: 'Kac.lintegral_returnTime_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Kac.lintegral_returnTime_eq_one

/-- info: 'Kac.setLAverage_returnTime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kac.setLAverage_returnTime
