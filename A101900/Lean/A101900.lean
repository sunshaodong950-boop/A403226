import Init

namespace A101900

/-- Signed row-sum equations determine the leading coefficient. -/
theorem determineFirst (x y tail : Int)
    (hx : x + tail = 0) (hy : y + tail = 0) : x = y := by
  omega

#print axioms determineFirst

end A101900
