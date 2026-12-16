import LipmDefs

namespace LIPM
open Finset
open scoped symmDiff

def bits (n v : ℕ) : Word := (range n).filter fun i => v.testBit i = true
def mask (v : ℕ) : Word := bits 32 v

/-- The two lists are related to the mathematical generators in separate proofs. -/
def rmRows : List ℕ := [0xffffffff,0xaaaaaaaa,0x88888888,0xcccccccc,0xa0a0a0a0,0xc0c0c0c0,0xf0f0f0f0,0xaa00aa00,0xcc00cc00,0xf000f000,0xff00ff00,0xaaaa0000,0xcccc0000,0xf0f00000,0xff000000,0xffff0000]
def qrRows : List ℕ := [0x921d47b6,0xa43a8f6c,0xc8751ed8,0x90ea3db1,0xa1d47b62,0xc3a8f6c4,0x8751ed89,0x8ea3db12,0x9d47b624,0xba8f6c48,0xf51ed890,0xea3db121,0xd47b6243,0xa8f6c487,0xd1ed890e,0xa3db121d]
def extraRows : List ℕ := [0xc7b6243a,0x8f6c4875,0x9ed890ea,0xbdb121d4,0xfb6243a8,0xf6c48751,0xed890ea3,0xdb121d47,0xb6243a8f,0xec48751e,0xd890ea3d,0xb121d47b,0xe243a8f6,0xc48751ed,0x890ea3db]

def lookup : ℕ := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
def byteWeight (v : ℕ) := (lookup >>> (4*(v%256)))%16
def mass (v : ℕ) := byteWeight v + byteWeight (v >>> 8) +
  byteWeight (v >>> 16) + byteWeight (v >>> 24)

def check (P : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], z => P z
  | h :: t, z => check P t z && check P t (z ^^^ h)

def audit (P : ℕ → Bool) : List ℕ → Bool
  | [] => true
  | h :: t => audit P t && check P t h

def test (qr : Bool) (v : ℕ) : Bool :=
  let k := mass v
  (k == 8 && (!qr || v % 16 != 15)) || k == 12 || k == 16 || k == 20 ||
    k == 24 || k == 32

end LIPM
