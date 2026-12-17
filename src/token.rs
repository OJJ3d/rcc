//! Token types shared by lexer, preprocessor and parser. Owned by contract; do not restructure.

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Span {
    pub file: u32,
    pub line: u32,
    pub col: u32,
}

impl Span {
    pub fn new(file: u32, line: u32, col: u32) -> Self {
        Self { file, line, col }
    }
    pub fn dummy() -> Self {
        Self { file: 0, line: 1, col: 1 }
    }
}

/// Maps file ids (stored in Span.file) to display names for diagnostics.
#[derive(Clone, Debug, Default)]
pub struct SourceMap {
    pub names: Vec<String>,
}

impl SourceMap {
    pub fn new() -> Self {
        Self { names: Vec::new() }
    }
    pub fn add(&mut self, name: &str) -> u32 {
        if let Some(i) = self.names.iter().position(|n| n == name) {
            return i as u32;
        }
        self.names.push(name.to_string());
        (self.names.len() - 1) as u32
    }
    pub fn name(&self, id: u32) -> &str {
        self.names.get(id as usize).map(|s| s.as_str()).unwrap_or("<unknown>")
    }
    pub fn fmt(&self, span: Span, kind: &str, msg: &str) -> String {
        format!("{}:{}:{}: {}: {}", self.name(span.file), span.line.max(1), span.col.max(1), kind, msg)
    }
    pub fn error(&self, span: Span, msg: &str) -> String {
        self.fmt(span, "error", msg)
    }
    pub fn warn(&self, span: Span, msg: &str) -> String {
        self.fmt(span, "warning", msg)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CharKind {
    Plain,
    Wide,
    Utf16,
    Utf32,
}

#[derive(Clone, Debug, PartialEq)]
pub struct NumLit {
    pub raw: String,
    pub is_float: bool,
    /// Integer value (wrapped to 128 bits) for integer literals.
    pub uval: u128,
    /// Floating value for floating literals.
    pub fval: f64,
    /// 'u' suffix (unsigned).
    pub unsigned: bool,
    /// 0 = none, 1 = L, 2 = LL (float: l/L long double, f/F float).
    pub long_count: u32,
    /// float suffix f/F present.
    pub float_suffix: bool,
    pub imaginary: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub enum TokKind {
    Ident(String),
    Number(NumLit),
    CharLit { value: u32, kind: CharKind },
    StringLit { bytes: Vec<u8>, kind: CharKind },
    Punct(String),
    Eof,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Token {
    pub kind: TokKind,
    pub span: Span,
    /// True if this token is the first token on its source line.
    pub at_beg: bool,
    /// True if whitespace preceded this token on its line.
    pub has_space: bool,
    /// True if a backslash-newline splice preceded this token (it continues
    /// the previous logical line even though its span line advanced).
    pub spliced_before: bool,
}

impl Token {
    pub fn new(kind: TokKind, span: Span, at_beg: bool, has_space: bool) -> Self {
        Self { kind, span, at_beg, has_space, spliced_before: false }
    }
    pub fn ident(s: &str, span: Span) -> Self {
        Token::new(TokKind::Ident(s.to_string()), span, false, true)
    }
    pub fn punct(s: &str, span: Span) -> Self {
        Token::new(TokKind::Punct(s.to_string()), span, false, true)
    }
    pub fn is_ident(&self, s: &str) -> bool {
        matches!(&self.kind, TokKind::Ident(x) if x == s)
    }
    pub fn is_punct(&self, s: &str) -> bool {
        matches!(&self.kind, TokKind::Punct(x) if x == s)
    }
    pub fn ident_str(&self) -> Option<&str> {
        match &self.kind {
            TokKind::Ident(x) => Some(x),
            _ => None,
        }
    }
    pub fn punct_str(&self) -> Option<&str> {
        match &self.kind {
            TokKind::Punct(x) => Some(x),
            _ => None,
        }
    }
    /// Text reconstruction used for stringification and diagnostics.
    pub fn describe(&self) -> String {
        match &self.kind {
            TokKind::Ident(x) => x.clone(),
            TokKind::Number(n) => n.raw.clone(),
            TokKind::CharLit { value, .. } => format!("'\\u{{{:x}}}'", value),
            TokKind::StringLit { bytes, .. } => format!("\"{}\"", String::from_utf8_lossy(bytes)),
            TokKind::Punct(x) => x.clone(),
            TokKind::Eof => "<eof>".to_string(),
        }
    }
}
