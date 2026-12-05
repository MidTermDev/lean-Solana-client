// The validator panel's chain data: this validator's vote account, its stake and the epoch, as mainnet's
// public RPC reports them, cached by the CDN so that many viewers cost one set of requests every 30 s.
// Only these accounts are ever asked about: it is not a general RPC proxy.
const RPC = 'https://api.mainnet-beta.solana.com';
const VOTE = 'Ht7wK9baFqZe1SPAkQZWbBzrJWuwQvMWjjSozko1Z48t';
const STAKE = '3oMBbp8SBE1iGW5aULKRjYohAMh9q8DRZnBLxcvmj2zT';
// lSOL's stake pool keeps what it delegates to this validator in its validator list: 73 bytes an entry,
// after a 9-byte header (active stake u64, transient stake u64, ..., vote account at +41)
const LSOL_LIST = 'AtxbaujmfLBKoYR9WPg9bnBBPCTUvE3rojrkBBe2jb4F';
const B58 = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
const VOTE_BYTES = Buffer.from([...VOTE].reduce((n, c) => n * 58n + BigInt(B58.indexOf(c)), 0n).toString(16).padStart(64, '0'), 'hex');
function poolStake(list) {
  if (!list || !list.value) return 0;
  const b = Buffer.from(list.value.data[0], 'base64');
  const n = b.readUInt32LE(5);
  for (let i = 0; i < n && 9 + 73 * (i + 1) <= b.length; i++) {
    const o = 9 + 73 * i;
    if (b.subarray(o + 41, o + 73).equals(VOTE_BYTES)) return Number(b.readBigUInt64LE(o) + b.readBigUInt64LE(o + 8));
  }
  return 0;
}

async function rpc(method, params) {
  const res = await fetch(RPC, {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params }),
    signal: AbortSignal.timeout(8000),
  });
  const body = await res.json();
  if (body.error) throw new Error(body.error.message);
  return body.result;
}

module.exports = async (req, res) => {
  try {
    const [epoch, votes, vote, stake, list] = await Promise.all([
      rpc('getEpochInfo', [{ commitment: 'confirmed' }]),
      rpc('getVoteAccounts', [{ votePubkey: VOTE, keepUnstakedDelinquents: true }]),
      rpc('getAccountInfo', [VOTE, { encoding: 'jsonParsed' }]),
      rpc('getAccountInfo', [STAKE, { encoding: 'jsonParsed' }]),
      rpc('getAccountInfo', [LSOL_LIST, { encoding: 'base64' }]).catch(() => null),
    ]);
    const current = votes.current[0] || null;
    const entry = current || votes.delinquent[0] || null;
    const delegation = stake && stake.value && stake.value.data.parsed.info.stake;
    res.setHeader('Cache-Control', 'public, s-maxage=30, stale-while-revalidate=120');
    res.status(200).json({
      epoch: epoch.epoch,
      slotIndex: epoch.slotIndex,
      slotsInEpoch: epoch.slotsInEpoch,
      slot: epoch.absoluteSlot,
      vote: VOTE,
      identity: entry ? entry.nodePubkey : null,
      commission: entry ? entry.commission : null,
      activeStake: entry ? entry.activatedStake : 0,
      delinquent: entry ? !current : null,      // true: mainnet lists it under "delinquent"; false: under "current"
      lastVote: entry ? entry.lastVote : null,
      voteBalance: vote && vote.value ? vote.value.lamports : 0,
      stake: STAKE,
      delegated: delegation ? Number(delegation.delegation.stake) : 0,
      activationEpoch: delegation ? Number(delegation.delegation.activationEpoch) : null,
      // all that is delegated to the validator (its own stake account and lSOL's), active or not yet
      lsolStake: poolStake(list),
      totalDelegated: (delegation ? Number(delegation.delegation.stake) : 0) + poolStake(list),
    });
  } catch (err) {
    res.status(502).json({ error: 'mainnet did not answer' });
  }
};
