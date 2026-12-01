import SymbolicNodeCheck
namespace OMA.S_oeis_a383586

private def packedPart (code offset bits : ℕ) : ℕ :=
  (code >>> offset) % (2 ^ bits)

private def decodeSigned (code : ℕ) : ℤ :=
  if code % 2 = 0 then (code / 2 : ℕ) else -((code / 2 : ℕ) : ℤ) - 1

def decodeAffineMemoNode (code : ℕ) : AffineMemoNode :=
  ⟨packedPart code 0 3, (packedPart code 3 12, packedPart code 15 12),
    fun k => (decodeSigned (packedPart code (27 + 17*k.val) 4),
      decodeSigned (packedPart code (31 + 17*k.val) 13)),
    fun i j => packedPart code (95 + 12*(3*i.val + if j.val < i.val then j.val else j.val - 1)) 12⟩

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxRecDepth 8192 in
example : affineMemoNodeCheck 3466 (0xa20208828828208a20a08a28028028a20a08a20828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28828228a20a08a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28a28828a28a28a28228a28a28a28a28a28a28a20a28a28a28a28228a20a28a28a08a08a20a28a28228828228a28a2aaa8a8aaaaaaa2aaaaaaaaaa8aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8aaaaaaaa2aaaaaaaaaa8aaaaa2aaaa2aaaaaaaaa288aaaa8aaa2a22a08ace68f9da9ba82a327784dbb0f2dddc76f3478b0a70dbb10b0a1a6e59a197b6a1a816cf2196f080327e38134a4e000080c0103020028000008040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : BitVec 3466)
    #[] (decodeAffineMemoNode 0x80000000080080000080080083ec81100054001006c48ec9) = true := by decide +kernel

end OMA.S_oeis_a383586
