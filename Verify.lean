import ThreeSitePricing.Chain
import ThreeSitePricing.Rare
import ThreeSitePricing.Padding

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- info: 'Strip.finite_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strip.finite_chain

/-- info: 'Strip.tile_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strip.tile_lower

/-- info: 'Strip.sharp_triangles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Strip.sharp_triangles

/-- info: 'Rare.count_of_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rare.count_of_moment

/-- info: 'Rare.price_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rare.price_lower

/-- info: 'Rare.slope_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rare.slope_upper

/-- info: 'Padding.height_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Padding.height_match

/-- info: 'Padding.common_value' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Padding.common_value

/-- info: 'Padding.loss_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Padding.loss_bound
