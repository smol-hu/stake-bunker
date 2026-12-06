#!/usr/bin/env python3
"""Tiny devnet RPC helper for devnet-demo.sh (stdlib only).
  devnet_tx.py latest ADDRESS      newest signature that touched ADDRESS
  devnet_tx.py stats SIG           one line: label-free "sig err cu size version"
"""
import base64, json, sys, time, urllib.request

URL = "https://api.devnet.solana.com"


def rpc(method, params):
    body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
    for attempt in range(8):
        try:
            req = urllib.request.Request(URL, body, {"content-type": "application/json"})
            r = json.load(urllib.request.urlopen(req, timeout=30))
            if "error" in r:
                raise RuntimeError(r["error"])
            return r["result"]
        except Exception as e:  # rate limit / not yet indexed: back off
            last = e
            time.sleep(2 + attempt * 2)
    raise last


def tx(sig):
    for _ in range(10):
        r = rpc("getTransaction", [sig, {"encoding": "base64", "commitment": "confirmed", "maxSupportedTransactionVersion": 1}])
        if r:
            return r
        time.sleep(3)
    raise SystemExit(f"transaction {sig} not found")


if sys.argv[1] == "latest":
    time.sleep(4)
    print(rpc("getSignaturesForAddress", [sys.argv[2], {"limit": 1, "commitment": "confirmed"}])[0]["signature"])
elif sys.argv[1] == "stats":
    r = tx(sys.argv[2])
    meta = r["meta"]
    size = len(base64.b64decode(r["transaction"][0]))
    print(json.dumps({"sig": sys.argv[2], "err": meta["err"], "cu": meta.get("computeUnitsConsumed"), "size": size, "version": r.get("version", "legacy")}))
