"""Replay the filing-order comparisons without modifying any account.

The default check uses the committed proof bytes and the December account tables.
Optional --receipts checks the public receipt chain too, and --upstream reads a
local upstream Git clone. No network or signing key is needed. The GitHub
search and the Lean runs are recorded observations, not rerun here.
"""

import argparse
from collections import Counter
import csv
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
PREFIX = "2026-12-29-"
UPSTREAM = "3b17727b13530d38e0b04e80774afdd99c7f0362"
# prerequisite, credited PR, PRs from commit, PRs from merge, file rows, public points
REVIEW = {
    7242: (6406, 7360, 39, 39, 39, 35),
    7656: (7472, 8776, 18, 18, 18, 35),
    163028: (117803, 173096, 204, 190, 218, 47),
    186457: (140599, 223746, 140, 137, 1125, 48),
    186877: (138285, 213947, 705, 701, 9560, 0),
    187469: (140042, 214304, 773, 769, 10988, 14),
}
# receipt -> prerequisite, credited PR, PRs from commit, file rows
DECEMBER_9 = {69169: (229900, 230067, 43, 44), 74534: (236941, 246591, 271, 421),
              74596: (124734, 258176, 63, 129)}
CONTROL = ".github/merger-site-yield"
OFF = hashlib.sha1(b"blob 4\0off\n").hexdigest()


def require(cond, text):
    if not cond:
        raise ValueError(text)


def git(where, *cmd):
    return subprocess.check_output(
        ["git", "-C", str(where), *cmd], env={**os.environ, "GIT_NO_LAZY_FETCH": "1"}
    )


def table(name):
    with (HERE / f"{PREFIX}{name}.tsv").open(encoding="utf-8") as file:
        return list(csv.DictReader(file, delimiter="\t"))


def time(stamp):
    require(re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d{3})?Z", stamp),
            "need a UTC timestamp")
    return datetime.fromisoformat(stamp[:-1] + "+00:00")


def check_commit(folder, head, path, oid, previous):
    """Compare a file at a merge commit and its actual first parent."""
    for rev, value in ((head, oid), (head + "^1", previous)):
        entry = git(folder, "ls-tree", rev, "--", path).decode()
        expect = "" if value is None else f"100644 blob {value}\t{path}\n"
        require(entry == expect, f"content at {rev} for {path}")


def check_prerequisite(upstream, commit, path, oid, stamp):
    check_commit(upstream, commit, path, oid, None)
    header = git(upstream, "cat-file", "commit", commit).split(b"\n\n", 1)[0]
    timestamp = next(s for s in header.splitlines() if s.startswith(b"committer ")).split()[-2]
    require(datetime.fromtimestamp(int(timestamp), timezone.utc) == time(stamp), "commit time")
    require(git(upstream, "rev-parse", UPSTREAM + ":" + path).decode().strip() == oid,
            "prerequisite changed")


def check_cases(cases, upstream=None):
    rows = table("prs")
    our = {int(x["pr"]): x for x in rows if int(x["pr"]) in REVIEW}
    credited = {x["target"] for x in table("profile")}
    require(len(cases) == len(REVIEW) and {int(r["filing"]) for r in cases} == set(REVIEW),
            "filing set")
    for row in cases:
        pr = int(row["filing"])
        earlier = our[pr]
        target = row["target"]
        proof = f"proofs/{target}.lean"
        pre = ("reductions/" + target.rsplit(".", 1)[0] if ".R" in target
               else "statements/" + target) + ".lean"
        info = tuple(int(row[n]) for n in ("prerequisite", "winning_pr", "prs", "from_github_merge",
                                           "file_rows", "displayed_points"))
        require(info == REVIEW[pr] and pr < info[1], "review pair or search window")
        require(int(row["file_rows"]) >= info[2], "incomplete file list")
        require(earlier["target"] == target and earlier["pr_path"] == proof, "wrong target")
        require(row["prerequisite_path"] == pre and target not in credited, "prerequisite or credit")
        require(earlier["created_at"] == row["filed_utc"], "filing time")
        order = [time(row[k]) for k in ("commit_utc", "merged_utc", "filed_utc",
                                        "other_filed_utc", "other_merged_utc")]
        require(order[0] <= order[1] < order[2] < order[3] < order[4], "filing chronology")
        require(row["credited_to"].lower() not in ("", "ddanila"), "solver")
        if pr in {163028, 187469}:
            require(row["final_ci"] == "-", "no GitHub check attached")
        else:
            require(re.fullmatch(r"https://github.com/lefttosolve2/open-math-agents/actions/runs/\d+/job/\d+",
                                 row["final_ci"]), "missing CI link")
        for key in ("prerequisite_commit", "prerequisite_blob", "original_commit", "original_blob",
                    "local_revision", "other_commit", "other_blob", "final_head", "final_blob"):
            require(re.fullmatch(r"[a-f0-9]{40}", row[key]), f"invalid {key}")
        require(earlier["head_commit"] == row["final_head"] and earlier["head_blob"] == row["final_blob"],
                "different final head")
        require(row["state"] == earlier["state"], "different merge state")
        require((row["original_commit"] == row["final_head"]) == (pr in {7242, 7656, 187469}),
                "head revision")
        require((row["original_blob"] == row["final_blob"]) == (pr != 186457), "original revision")
        require(row["original_blob"] != row["other_blob"], "identical to other proof")
        data = git(REPO, "show", row["local_revision"] + ":" + proof)
        header = f"blob {len(data)}\0".encode()
        require(hashlib.sha1(header + data).hexdigest() == row["original_blob"] and
                hashlib.sha256(data).hexdigest() == row["original_sha256"], "earlier proof bytes")
        if upstream:
            check_prerequisite(upstream, row["prerequisite_commit"], pre, row["prerequisite_blob"],
                               row["commit_utc"])
            check_commit(upstream, row["other_commit"], proof, row["other_blob"], None)
        if row["state"] == "MERGED":
            require(time(earlier["merged_at"]) > order[-1] and earlier["source"] == f"pull/{info[1]}",
                    "later merge or source mismatch")
            if upstream:
                check_commit(upstream, earlier["merge_commit"], proof, row["final_blob"], row["other_blob"])
        else:
            require(row["state"] == "CLOSED" and earlier["merged_at"] == "-", "closed PR")
        print(pr, target, info[1], order[3] - order[2], "earlier")


def check_order(order, upstream=None):
    """Match earlier site receipts to a later single proof by another solver."""
    receipts = {r["receipt"]: r for r in table("receipts")}
    ours = {(r["pr"], r["target"]): r for r in table("prs")}
    require(len(order) == len({r["receipt"] for r in order}) == 49, "receipt set")
    require(len({r["target"] for r in order}) == 49, "repeated target")
    require(Counter(r["result"] for r in order) == {"existing proof": 20, "already on main": 19,
            "-": 7, "earlier PR": 1, "expired": 1, "attribution": 1}, "outcomes")
    require(len({r["verdict_blob"] for r in order}) == 10, "verdict versions")
    require({r["logic_blob"] for r in order} == {"d32e7755619ee45cfdcc848a6d568ee058ce49a6"},
            "receipt logic version")
    for row in order:
        rec = receipts[row["receipt"]]
        path = f'proofs/{row["target"]}.lean'
        require(rec["record"] == "other" and rec["source"] == "pull/" + row["pr"]
                and rec["path"] == path and row["credited_to"].lower() not in ("", "ddanila"),
                "other solver or target")
        for field, key in (("received_utc", "received_at"), ("submission", "submission"),
                           ("blob", "blob"), ("decision", "state"), ("result", "reason")):
            require(row[field] == rec[key], field)
        if row["our_pr"] != "-":
            require((row["our_pr"], row["target"]) in ours, "our PR")
        require(time(row["received_utc"]) < time(row["opened_utc"]) < time(row["merged_utc"]),
                "order across channels")
        for name in ("commit", "first_parent", "at_merge", "verdict_blob"):
            require(re.fullmatch("[0-9a-f]{40}", row[name]), name)
        require(row["files"] == "1" and row["previous"] == "-" and row["blob"] != row["at_merge"],
                "first merge")
        require(row["merger_site_yield"] == "off" and row["control_blob"] == OFF, "yield switch")
        if upstream:
            commit = row["commit"]
            parent = git(upstream, "rev-parse", commit + "^1").decode().strip()
            require(parent == row["first_parent"], "first parent")
            check_commit(upstream, commit, path, row["at_merge"], None)
            check_commit(upstream, commit, CONTROL, OFF, OFF)
            for name, key in (("site_receipt.sh", "logic_blob"), ("verdict_one.sh", "verdict_blob")):
                oid = git(upstream, "rev-parse", parent + ":tools/" + name).decode().strip()
                require(oid == row[key], name)
    batch = [r for r in order if r["our_pr"] == "199602"]
    require(len(batch) == 14 and sum(int(r["pr"]) > 199602 for r in batch) == 11, "batch overlap")
    require({int(r["receipt"]) for r in order if r["received_utc"].startswith("2026-12-09")}
            == {74025, 74534, 74596, 74693}, "December 9 subset")
    # A later replacement is identical to our receipt. The first merge used different bytes.
    if upstream:
        earlier = next(r for r in order if r["receipt"] == "29754")
        check_commit(upstream, "706d5b486d87510cf6efffd4bdb98f39a95509ef", "proofs/mo-37582.lean",
                     earlier["blob"], earlier["at_merge"])
    print("49 receipts preceded the credited PR, including 14 in batch 199602.")


def check_replays(replays, cases, order, upstream=None):
    """Verify the exact files used for the nine recorded checker runs."""
    prs = {int(r["filing"]): r for r in cases}
    signed = {int(r["receipt"]): r for r in order}
    expected = set(REVIEW) | set(DECEMBER_9)
    require(len(replays) == len(expected) and {int(r["filing"]) for r in replays} == expected,
            "replay set")
    for row in replays:
        ref = int(row["filing"])
        target = row["target"]
        path = "proofs/" + target + ".lean"
        require(re.fullmatch("[0-9a-f]{40}", row["local_revision"]), "revision")
        if ref in REVIEW:
            case = prs[ref]
            require(row["channel"] == "pull" and row["prerequisite"] == case["prerequisite_path"]
                    and row["original_blob"] == case["original_blob"]
                    and row["prerequisite_blob"] == case["prerequisite_blob"]
                    and row["local_revision"] == case["local_revision"], "original PR")
        else:
            case = signed[ref]
            pre = ("statements/" + target if ".R" not in target
                   else "reductions/" + target.rsplit(".", 1)[0]) + ".lean"
            require(row["channel"] == "r" and row["prerequisite"] == pre
                    and row["original_blob"] == case["blob"], "original site receipt")
            require((int(row["prerequisite_pr"]), int(case["pr"]), int(row["prs"]),
                     int(row["file_rows"])) == DECEMBER_9[ref], "site review pair")
            require(time(row["commit_utc"]) <= time(row["merged_utc"]) < time(case["received_utc"]),
                    "prerequisite before receipt")
            require(case["other_receipts"] == "0", "older receipt")
            if upstream:
                check_prerequisite(upstream, row["merge_commit"], pre, row["prerequisite_blob"],
                                   row["commit_utc"])
        require(case["target"] == target, "replay target")
        data = git(REPO, "show", row["local_revision"] + ":" + path)
        require(len(data) == int(row["bytes"]) and hashlib.sha256(data).hexdigest() == row["sha256"]
                and hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() == row["original_blob"],
                "replay bytes")
        require(row["verdict"] == "accepted" and row["guard"] == "ok" and
                row["axioms"] == "propext, Classical.choice, Quot.sound", "checker record")
        require(row["theorem"] == ("OMA.disproof" if ref == 186457 else "OMA.solution"), "polarity")
        require(0 < float(row["seconds"]) < 1800 and int(row["rss_kib"]) > 0, "checker usage")
    print("Nine exact input files match the archived checker results.")


def check_receipts(cases, order, directory):
    account = runpy.run_path(str(HERE / f"{PREFIX}account.py"))
    account["check_log"](directory, table("receipts"))
    ends = {f"proofs/{r['target']}.lean": time(r["filed_utc"]) for r in cases}
    early = []
    limits = {f"proofs/{r['target']}.lean": time(r["received_utc"]) for r in order}
    earlier = Counter()
    for start in range(0, account["LAST"], 1000):
        page = json.loads((directory / f"log{start}").read_bytes())["receipts"]
        for item in page[:min(1000, account["LAST"] - start)]:
            fields = item["line"].split()
            if fields[4] in ends and time(fields[2]) <= ends[fields[4]]:
                early.append((fields[1], fields[4], fields[2], fields[7]))
            if (fields[4] in limits and fields[3].lower() != "ddanila"
                    and time(fields[2]) <= limits[fields[4]]):
                earlier[fields[4]] += 1
    require(all(int(r["other_receipts"]) == earlier[f"proofs/{r['target']}.lean"] for r in order),
            "earlier receipt count")
    require(early == [("1172", "proofs/mo-365050.lean", "2026-12-03T01:39:07.011Z",
                       "6c615c7ec3a1567eac9fa1c7")], "unexpected earlier signed proof")
    require(time(early[0][2]) < time(next(c["commit_utc"] for c in cases if c["target"] == "mo-365050")),
            "shadow receipt time")
    print("Only receipt 1172 predates any of the six PRs, before its prerequisite.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipts", type=Path)
    parser.add_argument("--upstream", type=Path)
    args = parser.parse_args()
    cases = table("filing-order")
    order = table("earlier-receipts")
    check_cases(cases, args.upstream)
    check_order(order, args.upstream)
    check_replays(table("proof-replays"), cases, order, args.upstream)
    if args.receipts:
        check_receipts(cases, order, args.receipts)
