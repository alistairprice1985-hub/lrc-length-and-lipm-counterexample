import LipmMasks

namespace LIPM

set_option maxRecDepth 8200 in
set_option maxHeartbeats 7000000 in
theorem rm_audit : audit (test false) rmRows = true := by
  decide +kernel

end LIPM
