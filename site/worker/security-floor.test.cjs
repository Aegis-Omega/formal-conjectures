// Copyright 2026 The Formal Conjectures Authors.
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

function checkSecurityFloor(manifest, lock) {
  const floors = { undici: '7.30.5', sharp: '0.35.5', ws: '8.23.1' };
  const errors = [];
  function atLeast(value, floor, allowCaret = false) {
    if (typeof value !== 'string') return false;
    const version = allowCaret && value.startsWith('^') ? value.slice(1) : value;
    const match = /^(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)$/.exec(version);
    if (!match) return false;
    const actual = match.slice(1).map(Number);
    const required = floor.split('.').map(Number);
    if (!actual.every(Number.isSafeInteger)) return false;
    for (let i = 0; i < 3; i++) {
      if (actual[i] !== required[i]) return actual[i] > required[i];
    }
    return true;
  }
  const overrides = manifest?.overrides;
  if (!overrides || typeof overrides !== 'object' || Array.isArray(overrides)) {
    return ['Missing or invalid manifest overrides'];
  }
  function inspectOverrides(node, root = true) {
    for (const [key, value] of Object.entries(node)) {
      for (const name of Object.keys(floors)) {
        if (key.startsWith(name + '@') || (!root && key === name)) {
          errors.push(`Unexpected scoped override for ${name}: ${key}`);
        }
      }
      if (value && typeof value === 'object') inspectOverrides(value, false);
    }
  }
  inspectOverrides(overrides);
  if (lock?.lockfileVersion !== 3 || !lock.packages ||
      typeof lock.packages !== 'object' || Array.isArray(lock.packages)) {
    return [...errors, 'Missing or unsupported lockfile packages'];
  }
  for (const [name, floor] of Object.entries(floors)) {
    if (!atLeast(overrides[name], floor, true)) {
      errors.push(`Manifest override for ${name} must be an exact or caret version >= ${floor}`);
    }
    const entries = Object.entries(lock.packages).filter(([path, meta]) =>
      path !== '' && (path === `node_modules/${name}` ||
      path.endsWith(`/node_modules/${name}`) || meta?.name === name));
    if (entries.length === 0) errors.push(`Missing locked ${name}`);
    for (const [path, meta] of entries) {
      if (!atLeast(meta?.version, floor)) {
        errors.push(`Locked ${path} must be a stable version >= ${floor}`);
      }
    }
  }
  return errors;
}

const assert = require('node:assert/strict');
const { test } = require('node:test');
const { readFileSync } = require('node:fs');
const { join } = require('node:path');
const manifest = JSON.parse(readFileSync(join(__dirname, 'package.json'), 'utf8'));
const lock = JSON.parse(readFileSync(join(__dirname, 'package-lock.json'), 'utf8'));

test('current manifest and every locked copy meet worker security floors', () => {
  assert.deepEqual(checkSecurityFloor(manifest, lock), []);
});

const fixtureManifest = { overrides: { undici: '^7.30.5', sharp: '^0.35.5', ws: '^8.23.1' } };
const fixtureLock = {
  lockfileVersion: 3,
  packages: {
    '': {},
    'node_modules/undici': { version: '7.30.5' },
    'node_modules/sharp': { version: '0.35.5' },
    'node_modules/ws': { version: '8.23.1' },
  },
};

test('minimum allowed fixture is accepted', () => {
  assert.deepEqual(checkSecurityFloor(fixtureManifest, fixtureLock), []);
});

for (const [name, low] of Object.entries({ undici: '7.30.4', sharp: '0.35.4', ws: '8.23.0' })) {
  test('reject lowered manifest floor: ' + name, () => {
    const m = structuredClone(fixtureManifest);
    m.overrides[name] = '^' + low;
    assert.ok(checkSecurityFloor(m, fixtureLock).some(e => e.includes('Manifest override for ' + name)));
  });
  test('reject vulnerable or below-policy lock entry: ' + name, () => {
    const l = structuredClone(fixtureLock);
    l.packages['node_modules/' + name].version = low;
    assert.ok(checkSecurityFloor(fixtureManifest, l).some(e => e.includes('Locked node_modules/' + name)));
  });
  test('reject nested below-policy copy: ' + name, () => {
    const l = structuredClone(fixtureLock);
    const path = 'node_modules/parent/node_modules/' + name;
    l.packages[path] = { version: low };
    assert.ok(checkSecurityFloor(fixtureManifest, l).some(e => e.includes('Locked ' + path)));
  });
  test('reject missing lock entry: ' + name, () => {
    const l = structuredClone(fixtureLock);
    delete l.packages['node_modules/' + name];
    assert.ok(checkSecurityFloor(fixtureManifest, l).some(e => e.includes('Missing locked ' + name)));
  });
}

test('reject scoped override that could bypass the global floor', () => {
  const m = structuredClone(fixtureManifest);
  m.overrides.miniflare = { undici: '7.28.0' };
  assert.ok(checkSecurityFloor(m, fixtureLock).some(e => e.includes('Unexpected scoped override for undici')));
});

test('reject version-qualified override that could bypass the global floor', () => {
  const m = structuredClone(fixtureManifest);
  m.overrides['ws@8.21.0'] = '8.21.0';
  assert.ok(checkSecurityFloor(m, fixtureLock).some(e => e.includes('Unexpected scoped override for ws')));
});

test('reject prerelease and unsupported lockfile', () => {
  const l = structuredClone(fixtureLock);
  l.packages['node_modules/undici'].version = '7.30.5-beta.1';
  assert.ok(checkSecurityFloor(fixtureManifest, l).some(e => e.includes('Locked node_modules/undici')));
  assert.ok(checkSecurityFloor(fixtureManifest, {}).includes('Missing or unsupported lockfile packages'));
});
