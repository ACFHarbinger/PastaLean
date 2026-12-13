import json


class _Buf:
    def __init__(self, t=""):
        self.t = t

    def read(self):
        return self.t

    def write(self, x):
        self.t = self.t + str(x)


def wrap(d):
    out = {}
    for k in d:
        out["*" + str(k)] = d[k]
    return out


def keys_only(ps):
    out = []
    for p in ps:
        out.append(p[0])
    return out


def as_str(o):
    return str(o)


if __name__ == "__main__":
    print(json.dumps({"z": 1, "a": 2, "m": 3}))
    print(json.dumps(json.loads('{"z": 1, "a": 2, "m": 3}')))
    print(json.loads('{"a": 1, "b": {"c": 2}}', object_hook=wrap))
    print(json.loads("{}", object_hook=wrap))
    print(json.loads('{"z": 1, "a": 2}', object_pairs_hook=keys_only))
    print(json.loads('{"a": 1}', object_hook=wrap, object_pairs_hook=keys_only))
    print(json.dumps({"ok": True}, default=as_str))
    b = _Buf()
    json.dump({"z": 1, "a": 2}, b)
    print(b.t)
    print(json.load(_Buf('{"z": 1, "a": 2}')))
    print(json.dumps({"b": 2, "a": 1}, separators=(",", ":")))
