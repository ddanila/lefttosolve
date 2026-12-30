
// Add to tests/ledger-renew.test.mjs after applying the desk stats change.
test("due display renewal respects a concurrent desk writer, then recovers", async () => {
  deskLedger();
  try {
    const job = await isolate();
    assert.equal((await job.mergesDue()).due, true);
    const started = now - 1;
    job.CRON.merges = started;
    const before = new Map(kv);
    assert.deepEqual(await job.renewLedgerMerges(), []);
    assert.equal(job.CRON.merges, started);
    assert.deepEqual(kv, before);
    job.CRON.merges = 0;
    assert.ok((await job.renewLedgerMerges()).length > 0);
    assert.equal(job.CRON.merges, 0);
    await settle();
  } finally { delete globalThis.__env.LIVE_COPY; }
});

test("a stale renewal marker cannot block a fresh desk snapshot", async () => {
  deskLedger();
  try {
    const job = await isolate();
    job.CRON.merges = now - 119_999;
    assert.equal(await job.renewDeskStats(), false);
    assert.equal(kv.has(deskKey), false);
    now++;
    assert.equal(await job.renewDeskStats(), true);
    assert.equal(job.CRON.merges, 0);
    assert.ok((await job.getStats("desk")).solved.length > 0);
  } finally { delete globalThis.__env.LIVE_COPY; }
});
