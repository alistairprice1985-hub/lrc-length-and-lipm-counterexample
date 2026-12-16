import LipmMasks

namespace LIPM

set_option maxRecDepth 8200 in
set_option maxHeartbeats 7000000 in
theorem qr_audit : audit (test true) qrRows = true := by
  decide +kernel

end LIPM
