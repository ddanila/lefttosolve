"""Generate a standalone Lean executable for checking every policy branch."""

import argparse
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import re

from assemble_policy import SOURCE, bit_domain_source, decode, strip_imports
from export_reset_policy import emit_delta_chunks, policy_layers


DECLARATION = re.compile(
    r"^(?:(?:private |protected )?(?:def|abbrev|structure|theorem|inductive) "
    r"(?P<name>[^\s(:{]+)|(?:namespace|end|open|variable|local)\b|/--|@\[)",
    re.MULTILINE,
)


def definitions(filename, names):
    source = (SOURCE / filename).read_text()
    boundaries = list(DECLARATION.finditer(source))
    selected = {}
    for boundary, next_boundary in zip(boundaries, boundaries[1:]):
        name = boundary["name"]
        if name in names:
            if name in selected:
                raise ValueError(f"{filename} contains multiple declarations of {name}")
            selected[name] = source[boundary.start():next_boundary.start()].strip()
    return "\n\n".join(selected[name] for name in names).replace("ℕ", "Nat")


def assemble_executable(domain, policy, *, forced=False):
    model = "DiagramPreimage.lean"
    collision_definitions = ("pendingDeadlines", "collisionFree", "viable", "visitViable", "checkViableBranch")
    if forced:
        collision_definitions += ("overdueDigit", "forcedPolicy")
    pieces = [
        "import Std",
        "namespace DiagramPreimage\nvariable (width : Nat → Nat)",
        definitions(model, ("Fields", "FieldMap")),
        "variable {width}",
        definitions(model, ("move", "Tables", "Tables.child", "digitWidth", "digitFieldMap")),
        "namespace Replay",
        definitions(model, ("Context", "Row", "seedMeaning")),
        "end Replay\nend DiagramPreimage",
        "namespace CertificateReset\nopen DiagramPreimage DiagramPreimage.Replay",
        definitions("CertificateReset.lean", (
            "PolicyRow", "policyFields", "labelAscendingFrom", "defaultPolicyDigit",
            "chooseLabel", "chooseIndexed", "contextKey", "PolicyCache",
            "PolicyCache.lookup", "PolicyCache.record", "cachedPolicyRun", "foldDiagramStatesWith",
        )),
        "end CertificateReset",
        "namespace DeadlineCollision\nopen DiagramPreimage DiagramPreimage.Replay CertificateReset",
        definitions("DeadlineCollision.lean", collision_definitions),
        "end DeadlineCollision",
        "namespace A284516ClosureData\nopen DiagramPreimage DiagramPreimage.Replay",
        bit_domain_source(*decode(domain.read_bytes()), 4, numeric=True, indexed=True),
        "end A284516ClosureData",
    ]
    policy_bytes = policy.read_bytes()
    encoded = StringIO()
    with redirect_stdout(encoded):
        emit_delta_chunks(policy_bytes, has_default=True, chunk_rows=16, indexed=True)
    pieces.append(strip_imports(encoded.getvalue()))
    row_count = sum(map(len, policy_layers(policy_bytes)[2]))
    choose = "chooseIndexed (fun i => (rows[i]?).join) A284516ResetPolicy.root true"
    if forced:
        choose = f"forcedPolicy ({choose})"
    pieces.append(f'''open DeadlineCollision CertificateReset DiagramPreimage

def main : IO Unit := do
  let rows : Array (Option PolicyRow) := Array.ofFn fun i : Fin {row_count} =>
    A284516ResetPolicy.readRow i.val
  let choose := {choose}
  let some (tables, root) := A284516ClosureData.domain
    | throw (IO.userError "missing domain")
  let child := tables.child
  for field in List.finRange (digitWidth 9) do
    let start ← IO.monoMsNow
    unless checkViableBranch child 9 (child 9 root field.val) 4 choose (fun tail => (field, tail)) do
      throw (IO.userError s!"policy coverage failed at field {{field.val}}")
    let finish ← IO.monoMsNow
    IO.println s!"field {{field.val}} passed in {{finish - start}} ms"
  IO.println "all 21 decoded policy branches passed"
''')
    return "\n\n".join(pieces)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("domain", type=Path, help="reachable-domain certificate")
    parser.add_argument("policy", type=Path, help="ascending override-policy certificate")
    parser.add_argument("--forced", action="store_true", help="take forced moves directly")
    args = parser.parse_args()
    print(assemble_executable(args.domain, args.policy, forced=args.forced))
