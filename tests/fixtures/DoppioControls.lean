/- Negative control only. Compiled into a temporary search path, never into the library. -/
namespace DoppioControls

theorem other : True := True.intro
theorem valid : True → True := fun h ↦ h
theorem hole : True := by sorry

end DoppioControls
