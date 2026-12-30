
// Append to tests/ledger-renew.test.mjs at 78200143. Uses its in-memory fixtures.
test("local renewal skips a writer that starts during the pending read", async () => {
  const job = await isolate();
  assert.equal((await job.mergesDue()).due, true);
  const before = new Map(kv);
  const pending = job.renewLedgerMerges();
  // The initial checks have run, but mergesDue() has not resolved yet.
  const started = now - 1;
  job.CRON.merges = started;
  const result = await pending;
  await settle();
  assert.deepEqual(result, []);
  assert.equal(job.CRON.merges, started);
  assert.deepEqual(kv, before);
});

test("local renewal admits one of two simultaneous due calls", async () => {
  const job = await isolate();
  assert.equal((await job.mergesDue()).due, true);
  const results = await Promise.all([job.renewLedgerMerges(), job.renewLedgerMerges()]);
  await settle();
  assert.equal(results.filter((keys) => keys.length > 0).length, 1);
  assert.equal(job.CRON.merges, 0);
  assert.equal((await job.mergesDue()).due, false);
});

test("local renewal becomes eligible at two minutes, including the boundary", async () => {
  const job = await isolate();
  const started = now - 119_999;
  job.CRON.merges = started;
  assert.deepEqual(await job.renewLedgerMerges(), []);
  assert.equal(job.CRON.merges, started);
  now++;
  assert.ok((await job.renewLedgerMerges()).length > 0);
  await settle();
  assert.equal(job.CRON.merges, 0);
  assert.equal((await job.mergesDue()).due, false);
});
