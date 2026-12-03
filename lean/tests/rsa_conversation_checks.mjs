// Finite checks for the conversation claims. Run with node lean/tests/rsa_conversation_checks.mjs.
import { readFileSync } from 'node:fs'

function requireTrue(test, label) {
  if (!test) throw new Error(label)
}

function isPrime(n) {
  if (n < 2) return false
  for (let d = 2; d * d <= n; d++) if (n % d === 0) return false
  return true
}

function primeAbove(bound, residue, modulus) {
  let n = residue + modulus * Math.max(0, Math.floor((bound - residue) / modulus) + 1)
  while (!isPrime(n)) n += modulus
  return n
}

function gcd(a, b) {
  while (b !== 0n) [a, b] = [b, a % b]
  return a < 0n ? -a : a
}

// Rational rank by integer row elimination and row-content normalization.
function rank(rows) {
  const a = rows.map(row => row.map(BigInt))
  let next = 0
  for (let j = 0; j < a[0].length && next < a.length; j++) {
    const pivot = a.findIndex((row, i) => i >= next && row[j] !== 0n)
    if (pivot < 0) continue
    ;[a[next], a[pivot]] = [a[pivot], a[next]]
    for (let i = next + 1; i < a.length; i++) {
      const entry = a[i][j]
      if (entry === 0n) continue
      const p = a[next][j]
      a[i] = a[i].map((v, k) => p * v - entry * a[next][k])
      const content = a[i].reduce(gcd, 0n)
      if (content > 1n) a[i] = a[i].map(v => v / content)
    }
    next++
  }
  return next
}

function pn(n, x) {
  const y = (x + 1) % n
  return 1 < y && y < n && n % y === 0 ? n / y : y
}

let pairs = 0, systems = 0, cyclicRanks = 0, powers = 0, collisions = 0, bitLengths = 0
const primes = [2, 3, 5, 7, 11, 13, 17, 19]
for (const p of primes) for (const q of primes.filter(q => q < p)) {
  const n = p * q, d = p - q, period = n - d
  const orbit = [0]
  for (let t = 1; t <= period; t++) orbit.push(pn(n, orbit[t-1]))
  requireTrue(orbit[period] === 0 && new Set(orbit.slice(0, period)).size === period, 'period')
  for (let r = 0; r < q; r++) {
    const rows = Array.from({length: q-r+1}, (_, i) => [1, ...orbit.slice(i, i+r)])
    const augmented = rows.map((row, i) => [...row, orbit[i+r]])
    requireTrue((rank(rows) === rank(augmented)) === (r === q-1), 'affine order')
    systems++
  }
  if (period <= 50) {
    const shifts = Array.from({length: period}, (_, i) =>
      Array.from({length: period}, (_, j) => orbit[(i+j) % period]))
    requireTrue(rank(shifts) === period, 'cyclic shift rank')
    cyclicRanks++
  }
  let values = Array.from({length: n}, (_, x) => x)
  for (let t = 0; t <= 2*n; t++) {
    let pieces = 1
    for (let x = 1; x < n; x++) if (values[x] !== values[x-1]+1) pieces++
    requireTrue(pieces <= 6, 'translation cover')
    values = values.map(x => pn(n, x))
    powers++
  }
  pairs++
}

for (let k = 0; k <= 14; k++) for (const bound of [0, 1000, 100000]) {
  const m = 2 ** (k+4), mod = BigInt(2 ** k)
  const p = primeAbove(bound, 3, m), q = primeAbove(p, 35, m)
  const r = primeAbove(bound, 7, m), s = primeAbove(r, 15, m)
  requireTrue((BigInt(p)*BigInt(q)) % mod === (BigInt(r)*BigInt(s)) % mod, 'low bits')
  requireTrue(p % 16 === q % 16 && r % 16 !== s % 16, 'factor classes')
  collisions++
}
for (let bits = 1; bits <= 24; bits++) {
  const prime = bits < 4 ? 3 : primeAbove(2 ** (bits-2)-1, 1, 2)
  requireTrue(((2*prime).toString(2).length === bits) === (bits >= 3), 'admissible length')
  bitLengths++
}
let atlasLabelings = 0
for (let size = 2; size <= 9; size++) {
  for (let mask = 1; mask < 2**size-1; mask++) {
    const zeroNodes = [], oneNodes = []
    for (let i = 0; i < size; i++) (mask & (1 << i) ? oneNodes : zeroNodes).push(i-4)
    for (let x = -4; x < size-4; x++) {
      const a = zeroNodes.reduce((v, z) => v * BigInt(x-z), 1n)
      const b = oneNodes.reduce((v, z) => v * BigInt(x-z), 1n)
      requireTrue(a+b !== 0n && (oneNodes.includes(x) ? a === a+b : a === 0n), 'rational labels')
    }
    atlasLabelings++
  }
}
const recordedCases = readFileSync(new URL('../sources/recovered/conversations/certificates/RecoveredCases.lean', import.meta.url), 'utf8')
const factorClaims = [...recordedCases.matchAll(/RecoveryCertificates\.checkFactor (\d+) (\d+) (\d+) = true/g)]
const squareClaims = [...recordedCases.matchAll(/RecoveryCertificates\.SquareWitness (\d+) (\d+) (\d+) (\d+) :=/g)]
requireTrue(factorClaims.length === 18 && squareClaims.length === 18, 'recorded statement count')
requireTrue((recordedCases.match(/^theorem /gm) ?? []).length === factorClaims.length + squareClaims.length,
  'every recorded theorem represented in the arithmetic replay')
for (const match of factorClaims) {
  const [n, p, q] = match.slice(1).map(BigInt)
  requireTrue(1n < p && p < n && 1n < q && q < n && p*q === n, 'recorded proper factors')
}
for (const match of squareClaims) {
  const [n, k, x, y] = match.slice(1).map(BigInt)
  requireTrue(k > 0n && x > y && x*x === k*n + y*y, 'recorded square identity')
}
console.log(JSON.stringify({pairs, systems, cyclicRanks, powers, collisions, bitLengths, atlasLabelings,
  recordedProperProducts: factorClaims.length, recordedSquareIdentities: squareClaims.length}))
