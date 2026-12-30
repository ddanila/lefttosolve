import copy
import hashlib
import unittest

from compare_declarations import compare, digest


class CompareDeclarationsTests(unittest.TestCase):
    def setUp(self):
        module = ["FormalConjectures", "Example"]
        self.target = ["Example", "claim"]
        self.closure = {
            "module": module, "theorem": self.target, "local_constants": [
                {"module": module, "name": self.target,
                 "content": {"kind": "theorem", "type": 3, "value": None}},
                {"module": module, "name": ["Example", "size"],
                 "content": {"kind": "definition", "type": 1, "value": 2}},
            ]
        }
        self.task = {"dependency": {
            "theorem": self.target.copy(),
            "module": module.copy(),
            "local_constants": [
                {"name": r["name"].copy(), "module": module.copy(), "kind": r["content"]["kind"],
                 "sha256": digest(r["content"])}
                for r in self.closure["local_constants"]
            ]
        }}
        self.seal()

    def seal(self):
        self.task["dependency_identity_sha256"] = digest(self.task["dependency"])

    def test_digest_matches_canonical_json(self):
        raw = '{"a":"√","b":1}\n'.encode()
        self.assertEqual(digest({"b": 1, "a": "√"}), "sha256:" + hashlib.sha256(raw).hexdigest())

    def test_order_does_not_matter(self):
        expected = compare(self.task, self.closure)
        self.closure["local_constants"].reverse()
        self.assertEqual(expected, compare(self.task, self.closure))

    def test_changed_type_or_body_is_detected(self):
        for i, key in [(0, "type"), (1, "type"), (1, "value")]:
            with self.subTest(i=i, key=key):
                changed = copy.deepcopy(self.closure)
                changed["local_constants"][i]["content"][key] += 1
                with self.assertRaisesRegex(ValueError, "declaration mismatch"):
                    compare(self.task, changed)

    def test_extra_missing_or_duplicate(self):
        for name in (["Another"], self.target, None):
            with self.subTest(name=name):
                changed = copy.deepcopy(self.closure)
                if name is None:
                    changed["local_constants"].pop()
                else:
                    changed["local_constants"].append({"name": name})
                with self.assertRaises(ValueError):
                    compare(self.task, changed)

    def test_component_boundaries_matter(self):
        self.closure["local_constants"][1]["name"] = ["Example.size"]
        with self.assertRaisesRegex(ValueError, "declarations differ"):
            compare(self.task, self.closure)

    def test_owner_matters(self):
        self.closure["local_constants"][1]["module"] = ["Other"]
        with self.assertRaisesRegex(ValueError, "declaration mismatch"):
            compare(self.task, self.closure)

    def test_invalid_identity(self):
        self.task["dependency"]["theorem"] = ["Different"]
        with self.assertRaisesRegex(ValueError, "identity"):
            compare(self.task, self.closure)

    def test_wrong_target(self):
        self.task["dependency"]["theorem"] = ["Different"]
        self.seal()
        with self.assertRaisesRegex(ValueError, "theorem mismatch"):
            compare(self.task, self.closure)

    def test_no_target(self):
        for obj in (self.closure, self.task["dependency"]):
            obj["local_constants"].pop(0)
        self.seal()
        with self.assertRaisesRegex(ValueError, "missing target"):
            compare(self.task, self.closure)

    def test_def_in_place_of_theorem(self):
        self.closure["local_constants"][0]["content"]["kind"] = "definition"
        with self.assertRaisesRegex(ValueError, "expected the target"):
            compare(self.task, self.closure)

    def test_proof_term_is_out_of_scope(self):
        self.closure["local_constants"][0]["content"]["value"] = 0
        with self.assertRaisesRegex(ValueError, "expected the target"):
            compare(self.task, self.closure)
