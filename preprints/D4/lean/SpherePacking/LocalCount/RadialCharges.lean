import CountRadialData

/-! Direct checks of the two packed matrices for each separation charge. -/
namespace D4.Radial
set_option maxHeartbeats 50000000
set_option maxRecDepth 65536

theorem paid0 : charges0.all Charge.ok = true := by decide +kernel
theorem paid1 : charges1.all Charge.ok = true := by decide +kernel

#print axioms paid0
#print axioms paid1
end D4.Radial
