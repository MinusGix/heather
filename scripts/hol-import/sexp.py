"""Reader for the exporter's S-expressions (export.sml)."""
import re
TOKEN = re.compile(r'\(|\)|"(?:[^"\\]|\\.)*"|[^\s()"]+')

def parse_all(text):
    out, stack = [], []
    for m in TOKEN.finditer(text):
        t = m.group(0)
        if t == '(':
            stack.append([])
        elif t == ')':
            done = stack.pop()
            (stack[-1] if stack else out).append(done)
        else:
            if t[0] == '"':
                t = ('s', re.sub(r'\\(.)', r'\1', t[1:-1]))
            (stack[-1] if stack else out).append(t)
    assert not stack
    return out

def s(x):
    """The string of a quoted atom."""
    assert isinstance(x, tuple) and x[0] == 's', x
    return x[1]
