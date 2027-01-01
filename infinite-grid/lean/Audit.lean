import Grid
set_option linter.hashCommand false

/-! Inspect the statements, their meaning, and the complete dependency cones. -/
#print Grid.cart
#print Grid.P
#print Grid.L
#print Grid.FinitePart
#print Grid.Two
#print Grid.Connected
#print Grid.Cycles
#print Grid.Partition
#print Grid.DoubleRay
#print Grid.Lines
#print Grid.Rays
#print Grid.Hamilton
#print Grid.Continuum
#print Grid.RayClasses
#print Grid.Classes
#print Grid.isoSetoid
#print Grid.Iso
#print Grid.World.Cover
#print Grid.Move

#check Grid.infinite_product
#check Grid.infinite_grid
#check Grid.three_rays
#check Grid.mixed_product
#check Grid.square_grid
#check Grid.lattice_product
#check Grid.Example.rigidity

#print axioms Grid.infinite_product
#print axioms Grid.infinite_grid
#print axioms Grid.grid_existence
#print axioms Grid.cycle_grid
#print axioms Grid.three_rays
#print axioms Grid.mixed_product
#print axioms Grid.square_grid
#print axioms Grid.World.product_criterion
#print axioms Grid.protected_product
#print axioms Grid.Plane.cover
#print axioms Grid.Red.cover
#print axioms Grid.Layout.cover
#print axioms Grid.Frame.cover
#print axioms Grid.retain
#print axioms Grid.continuum_of_cover
#print axioms Grid.connected_ray
#print axioms Grid.selection
#print axioms Cells.ordered
#print axioms Grid.Cuts.criterion
#print axioms Grid.lattice_product
#print axioms Grid.cayley_application
#print axioms Grid.finite_product
#print axioms Bermond.hamiltonDecomposition_boxProd
#print axioms Grid.Example.seven
#print axioms Grid.Example.rigidity
#print axioms Grid.Parity.cylinder_even
